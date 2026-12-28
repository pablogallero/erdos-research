#!/usr/bin/env python3
"""Session 255: paper/omega6-verification.md -> LaTeX (article) -> PDF. The Markdown file stays the only source.

What it does:
  * title from the `#` line; the internal block quote at the top is dropped; `## Abstract` becomes the abstract;
  * `## 3. Title` becomes \\section{Title}, after checking that LaTeX will give it the same number (the text says "§3");
  * `inline code` becomes mathematics (`σ(n) ≥ 2n`, `3^{E*} m`) or typewriter text (paths, Lean names, commands), see is_code();
  * [CLOSED...] and [wording: ...] placeholders are printed in red. While there is any of them, a "State on" line, a remark
    "before submission" or no --author, the first page says DRAFT and the output lists what is left ("to do");
  * checks: the digits of the Markdown and of the LaTeX body are the same sequence (no figure lost or changed), no character
    without a LaTeX translation, no TeX error, no missing glyph, no line that sticks out by more than 5 pt.

Usage: python3 -I scripts/build_note_pdf.py OUTDIR [--author NAME] [--date TEXT] [--note FILE] [--show-code]
  OUTDIR gets omega6-verification.tex and .pdf (use a directory outside the repository while the note is a draft).
  pandoc and pdflatex are taken from $PANDOC and $PDFLATEX, or downloaded once into OUTDIR/tools (GitHub releases, linux arm64,
  pinned SHA-256; about 90 MB).
Exit code: 0 = built and all checks passed, 1 = a check failed (printed), 2 = usage or tools.
It publishes nothing. Uploading the result is Pablo's decision.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tarfile
import urllib.request

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
NOTE = os.path.join(ROOT, 'paper/omega6-verification.md')
TOOLS = {
    'PANDOC': ('https://github.com/jgm/pandoc/releases/download/3.5/pandoc-3.5-linux-arm64.tar.gz',
               '1bd96209bb16a0c0890d1f55eac5d4b6faac975bee20bf703df263f0408f2b51', 'pandoc-3.5/bin/pandoc'),
    'PDFLATEX': ('https://github.com/rstudio/tinytex-releases/releases/download/v2026.12.04/TinyTeX-1-linux-arm64-v2026.12.04.tar.xz',
                 'ab5174fd70b58286c20861129026f9de0943fdc04705b6db9d18018e4e7e313a', '.TinyTeX/bin/aarch64-linux/pdflatex'),
}
# Unicode -> LaTeX, in math mode. The same table is declared for ordinary text through \ensuremath.
MATH = {
    'σ': r'\sigma', 'ω': r'\omega', 'δ': r'\delta', 'ρ': r'\rho', '∏': r'\prod', '≥': r'\ge', '≤': r'\le', '≈': r'\approx',
    '∈': r'\in', '∉': r'\notin', '∪': r'\cup', '∣': r'\mid', '∤': r'\nmid', '⇒': r'\Rightarrow', '⇐': r'\Leftarrow',
    '↦': r'\mapsto', '⌊': r'\lfloor', '⌋': r'\rfloor', '·': r'\cdot', '×': r'\times', '−': '-', '±': r'\pm', '…': r'\dots',
    '∎': r'\blacksquare',
}
SUB = dict(zip('₀₁₂₃₄₅₆₇₈₉ᵢⱼ', '0123456789ij'))
SUP = dict(zip('⁰¹²³⁴⁵⁶⁷⁸⁹', '0123456789'))
MATH_WORDS = {'prime', 'top'}      # English words allowed inside a formula
LINK = re.compile(r'(?:(doi:|arXiv:)(?=\d)|(?=(?:github\.com|erdosproblems\.com|ideaexchange\.uakron\.edu)/))([\w./-]*[\w/])([.,;)]*)')
CODE_ONLY = {'ub < 2', 'sb', 'ub'}  # variables of Kawane's program, too short for the rule in is_code()


def is_code(s):
    """Typewriter text, not a formula: a word of three letters or more, a snake_case name, or a known program variable."""
    return s in CODE_ONLY or any(w not in MATH_WORDS for w in re.findall(r'[A-Za-z]{3,}', s)) or bool(re.search(r'_(?!top\b)[A-Za-z]{2}', s))


def tt(s):
    esc = {'\\': r'\textbackslash{}', '{': r'\{', '}': r'\}', '_': r'\_', '#': r'\#', '&': r'\&', '%': r'\%', '$': r'\$',
           '^': r'\^{}', '~': r'\textasciitilde{}', ' ': r'\ '}
    out = ''
    for c in s:
        out += '{-}' if c == '-' else esc.get(c, c)  # {-}: no -- ligature
        if c in '/_.-=,':
            out += r'\allowbreak{}'
    return r'\texttt{' + out + '}'


def math(s):
    """The formulas of the note. ^ and _ take a {group}, a (group) with a sign (3^(−E); printed without brackets), a number, or one letter
    (with its own subscript)."""
    def group(i):  # s[i] is '{' or '(': index after the matching bracket
        depth, (left, right) = 0, ('{}' if s[i] == '{' else '()')
        for k in range(i, len(s)):
            depth += (s[k] == left) - (s[k] == right)
            if depth == 0:
                return k + 1
        raise ValueError(f'unbalanced braces: {s}')

    out, i = '', 0
    while i < len(s):
        c = s[i]
        if c in '^_':
            if s[i + 1] == '{' or s.startswith('(−', i + 1):
                j = group(i + 1)
                arg = math(s[i + 2:j - 1])
            elif m := re.compile(r'\d+').match(s, i + 1):
                j, arg = m.end(), m[0]
            elif s.startswith('_top', i):
                j, arg = i + 4, r'\mathrm{top}'
            else:
                j = i + 2
                while j < len(s) and s[j] in SUB:
                    j += 1
                arg = math(s[i + 1:j])
            out, i = out + c + '{' + arg + '}', j
        elif c in SUB or c in SUP:
            table, j = (SUB, i) if c in SUB else (SUP, i)
            while j < len(s) and s[j] in table:
                j += 1
            out += ('_' if table is SUB else '^') + '{' + ''.join(table[x] for x in s[i:j]) + '}'
            i = j
        elif c == '*' and i and s[i - 1].isalpha():
            out, i = out + '^{*}', i + 1
        elif c in '{}':
            out, i = out + '\\' + c, i + 1
        elif s.startswith('prime', i):
            out, i = out + r'\text{ prime}', i + 5
        elif c in MATH:
            out, i = out + MATH[c] + ' ', i + 1
        elif c.isascii():
            out, i = out + c, i + 1
        else:
            raise ValueError(f'no LaTeX for {c!r} in {s!r}')
    return out


def raw(t):
    return {'t': 'RawInline', 'c': ['latex', t]}


def text_of(x):
    if isinstance(x, list):
        return ''.join(map(text_of, x))
    if isinstance(x, dict):
        return {'Str': lambda: x['c'], 'Space': lambda: ' ', 'SoftBreak': lambda: ' ', 'Code': lambda: x['c'][1]}.get(
            x['t'], lambda: text_of(x.get('c', [])))()
    return ''


def walk(x, seen):
    """Pandoc AST -> pandoc AST with the inline code, the placeholders and the grouped digits as raw LaTeX."""
    if isinstance(x, dict):
        if x.get('t') == 'Code':
            s = x['c'][1]
            seen.append((is_code(s), s))
            return raw(tt(s) if is_code(s) else '$' + math(s) + '$')
        if x.get('t') == 'Str' and (m := LINK.fullmatch(x['c'])):
            url = {'doi:': 'https://doi.org/', 'arXiv:': 'https://arxiv.org/abs/'}.get(m[1], 'https://') + m[2]
            return raw(rf'\href{{{url}}}{{{(m[1] or "") + re.sub("([/.])", r"\1\\allowbreak ", m[2])}}}' .replace('_', r'\_') + m[3])
        y = {k: walk(v, seen) for k, v in x.items()}
        if x.get('t') == 'Strong' and re.match(r'\[(CLOSED|wording)', text_of(x)):
            return {'t': 'Span', 'c': [['', [], []], [raw(r'\textcolor{red}{'), y, raw('}')]]}
        return y
    if isinstance(x, list):
        y = [walk(v, seen) for v in x]
        for i in range(1, len(y) - 1):  # 22 110 180: thin spaces that do not break
            a, b, c = y[i - 1:i + 2]
            if (all(isinstance(v, dict) for v in (a, b, c)) and a.get('t') == c.get('t') == 'Str' and b.get('t') in ('Space', 'SoftBreak')
                    and re.search(r'(^|\D)\d{1,3}$', a['c']) and re.match(r'\d{3}(\D|$)', c['c'])):
                y[i] = raw(r'\,')
        return y
    return x


def digits(s):
    for table in (SUB, SUP):
        for u, a in table.items():
            s = s.replace(u, a)
    return ''.join(re.findall(r'[0-9]', s))


PREAMBLE = r'''\documentclass[11pt,a4paper]{article}
%% Generated by scripts/build_note_pdf.py from paper/omega6-verification.md. Do not edit: change the Markdown and run it again.
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern}
\usepackage[margin=2.5cm]{geometry}
\usepackage{amsmath,amssymb}
\usepackage{longtable,booktabs,array,calc}
\usepackage{xcolor}
\usepackage[hidelinks]{hyperref}
%s
\providecommand{\tightlist}{\setlength{\itemsep}{2pt}\setlength{\parskip}{0pt}}
\setlength{\emergencystretch}{3em}
\renewcommand{\arraystretch}{1.15}
\allowdisplaybreaks
\title{%s}
\author{%s}
\date{%s}
\begin{document}
\maketitle
'''


def tool(name, outdir):
    if os.environ.get(name):
        return os.environ[name]
    url, sha, exe = TOOLS[name]
    base = os.path.join(outdir, 'tools', name.lower())
    path = os.path.join(base, exe)
    if not os.path.exists(path):
        os.makedirs(base, exist_ok=True)
        data = urllib.request.urlopen(url, timeout=300).read()
        if hashlib.sha256(data).hexdigest() != sha:
            sys.exit(f'{url}: wrong SHA-256')
        arc = os.path.join(base, 'archive')
        with open(arc, 'wb') as f:
            f.write(data)
        with tarfile.open(arc) as t:
            t.extractall(base, filter='data')
        os.remove(arc)
    return path


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('outdir')
    ap.add_argument('--note', default=NOTE, help='another copy of the note (for rehearsals)')
    ap.add_argument('--author')
    ap.add_argument('--date', default='')
    ap.add_argument('--show-code', action='store_true', help='list how every inline code span was read')
    a = ap.parse_args()
    out = os.path.abspath(a.outdir)
    os.makedirs(out, exist_ok=True)
    pandoc, pdflatex = tool('PANDOC', out), tool('PDFLATEX', out)
    bad = []

    lines = open(a.note, encoding='utf8').read().split('\n')
    assert lines[0].startswith('# '), 'the note must start with its title'
    title, k = lines[0][2:], 1
    while not lines[k].startswith('## '):
        if lines[k] and lines[k][0] != '>':
            bad.append(f'line {k + 1}: text before the abstract that is not in the block quote, dropped')
        k += 1
    todo = [f'line {i}: {m[0].strip()}' for i, l in enumerate(lines, 1) for m in re.finditer(r'\[(?:CLOSED|wording)[^\]]*\]|State on|[^.;,—]*before submission', l)]
    draft = bool(todo) or not a.author
    body, n = [], 0
    for l in lines[k:]:
        if m := re.match(r'## (\d+)\. (.*)', l):
            n += 1
            if int(m[1]) != n:
                bad.append(f'section {m[1]} would be printed as {n}')
            l = '# ' + m[2]
        elif l.startswith('## '):
            l = '# ' + l[3:] + ' {-}'
        body.append(l)

    run = lambda args, text: subprocess.run([pandoc, *args], input=text, capture_output=True, text=True, check=True).stdout
    ast = json.loads(run(['-f', 'markdown-tex_math_dollars-raw_tex-auto_identifiers-citations', '-t', 'json'], '\n'.join(body)))
    seen = []
    ast['blocks'] = walk(ast['blocks'], seen)
    tex = run(['-f', 'json', '-t', 'latex', '--wrap=preserve'], json.dumps(ast))
    if a.show_code:
        for code, s in sorted(set(seen)):
            print('code ' if code else 'math ', s, '' if code else '   ->   ' + math(s))
    tex, k = re.subn(r'\\section\*\{Abstract\}.*\n(?s:(.*?))(?=\\section\{)', lambda m: '\\begin{abstract}\n' + m[1].strip() + '\n\\end{abstract}\n\n', tex, count=1)
    if k != 1:
        bad.append('abstract not found')

    tex = tex.replace('{[}CLOSED{]}', r'\textcolor{red}{{[}CLOSED{]}}')
    plain = re.sub(r'\\href\{[^}]*\}|\\real\{[\d.]+\}|\\(tabcolsep|columnwidth) \* \d+|\(\\linewidth - \d+|\\def\\labelenumi\{[^\n]*|\{enumi+\}\{\d+\}', '', tex)
    d1 = digits(re.sub(r'(?m)^\d+\. ', '', '\n'.join(body)))
    d2 = digits(plain)
    if d1 != d2:
        i = next((i for i, (x, y) in enumerate(zip(d1, d2)) if x != y), min(len(d1), len(d2)))
        bad.append(f'digits differ from position {i}: note …{d1[max(0, i - 20):i + 20]}…, LaTeX …{d2[max(0, i - 20):i + 20]}…')
    print(f'{len(seen)} code spans ({sum(1 for c, _ in seen if not c)} formulas), {len(d1)} digits compared')

    decl = [rf'\DeclareUnicodeCharacter{{{ord(u):04X}}}{{\ensuremath{{{t}}}}}' for u, t in MATH.items() if u not in '…·×±']
    decl += [rf'\DeclareUnicodeCharacter{{{ord(u):04X}}}{{\textsubscript{{{t}}}}}' for u, t in SUB.items()]
    decl += [rf'\DeclareUnicodeCharacter{{{ord(u):04X}}}{{\textsuperscript{{{t}}}}}' for u, t in SUP.items()]
    author = a.author or r'{\color{red}[author: to be decided]}'
    date = (r'{\color{red}\textbf{DRAFT, not for publication}} ' if draft else '') + a.date
    full = PREAMBLE % ('\n'.join(decl), run(['-f', 'markdown', '-t', 'latex'], title).strip(), author, date) + tex + '\n\\end{document}\n'
    path = os.path.join(out, 'omega6-verification.tex')
    with open(path, 'w', encoding='utf8') as f:
        f.write(full)

    for _ in range(3):  # longtable needs the widths of the previous run
        r = subprocess.run([pdflatex, '-no-shell-escape', '-interaction=nonstopmode', '-halt-on-error', os.path.basename(path)],
                           cwd=out, capture_output=True, text=True, errors='replace')
        if r.returncode:
            print(r.stdout[-3000:])
            bad.append('pdflatex failed')
            break
    log = open(path[:-4] + '.log', encoding='utf8', errors='replace').read()
    bad += sorted(set(re.findall(r'Missing character: .*|LaTeX Warning: Reference .*', log)))
    bad += [m[0] for m in re.finditer(r'Overfull \\hbox \(([\d.]+)pt too wide\).*', log) if float(m[1]) > 5]
    if m := re.search(r'Output written on .*', log):
        print(m[0])
    print(f'{"DRAFT" if draft else "FINAL"}: {path[:-4]}.pdf')
    for t in todo + ([] if a.author else ['no --author']):
        print('to do ', t)
    for b in bad:
        print('PROBLEM', b)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())

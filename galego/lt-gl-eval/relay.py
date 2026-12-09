import http.server, urllib.request, urllib.error, sys
BASE = "https://repo.maven.apache.org/maven2"
class H(http.server.BaseHTTPRequestHandler):
    def _go(self, head):
        try:
            with urllib.request.urlopen(BASE + self.path, timeout=120) as r:
                data = r.read()
            self.send_response(200); self.send_header("Content-Length", str(len(data))); self.end_headers()
            if not head: self.wfile.write(data)
        except urllib.error.HTTPError as e:
            self.send_response(e.code); self.send_header("Content-Length","0"); self.end_headers()
        except Exception:
            self.send_response(502); self.send_header("Content-Length","0"); self.end_headers()
    def do_GET(self): self._go(False)
    def do_HEAD(self): self._go(True)
    def log_message(self, *a): pass
http.server.ThreadingHTTPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()

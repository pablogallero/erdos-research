# Image that runs Kawane's third-party C++ verifier (Zenodo 24995153, v3, CC-BY-4.0) for Erdős #470, ω = 6.
# Session 206; notes/kawane-v3-review.md ("Session 206"). Build from the repository root:
#   docker build -f deploy/kawane/Dockerfile -t erdos-kawane-verify:<git-sha> .
# The node is arm64: build for linux/arm64 (e.g. `docker buildx build --platform linux/arm64 ...`).
# The build stage only COMPILES the third-party code (it has network for apt); it never RUNS it.
# The binary runs only in the Job deploy/kawane/job.yaml (namespace pgal: default-deny + allow-dns, no egress).
FROM debian:bookworm-slim AS build
RUN apt-get update && apt-get install -y --no-install-recommends g++ libgomp1 unzip coreutils \
    && rm -rf /var/lib/apt/lists/*
COPY notes/data/kawane-v3/kawane-erdos470-v3.zip.part00 notes/data/kawane-v3/kawane-erdos470-v3.zip.part01 \
     notes/data/kawane-v3/kawane-erdos470-v3.zip.part02 /src/
# The zip must be the one whose SHA-256 is printed in the PDF (and in notes/data/kawane-v3/SHA256SUMS).
RUN cd /src && cat kawane-erdos470-v3.zip.part00 kawane-erdos470-v3.zip.part01 kawane-erdos470-v3.zip.part02 > k.zip \
    && echo "c63626429c96612e77be38fd6cebf09573e49baf04619fad8acee931de66b88a  k.zip" | sha256sum -c - \
    && unzip -q k.zip scripts/verify_part1_opan6_full.cpp fixed_omega6_summary.json \
    && g++ -O3 -std=c++17 -fopenmp scripts/verify_part1_opan6_full.cpp -o /kawane-verify \
    && sha256sum scripts/verify_part1_opan6_full.cpp /kawane-verify > /kawane-verify.sha256

FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends libgomp1 \
    && rm -rf /var/lib/apt/lists/*
COPY --from=build /kawane-verify /kawane-verify.sha256 /usr/local/bin/
COPY --from=build /src/fixed_omega6_summary.json /usr/local/share/kawane/fixed_omega6_summary.json
USER 10001:10001
ENTRYPOINT ["/usr/local/bin/kawane-verify"]

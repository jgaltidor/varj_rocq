FROM rocq/rocq-prover:9.2

# Language server for the VsRocq VS Code extension (not included in the image).
RUN opam update && opam install -y vsrocq-language-server && opam clean -a -c -s --logs

# pdftotext and pdftoppm, so Claude Code can read the papers that
# scripts/fetch-references.sh downloads.
USER root
RUN apt-get update \
  && apt-get install -y --no-install-recommends poppler-utils \
  && rm -rf /var/lib/apt/lists/*
USER rocq

# Claude Code and gh keep their logins and settings here, in Docker volumes
# (see devcontainer.json). Creating the folders now, as user rocq, makes new
# volumes start out owned by rocq; the image has no passwordless sudo to fix
# that later.
RUN mkdir -p /home/rocq/.claude /home/rocq/.config/gh

FROM rocq/rocq-prover:9.2

# Language server for the VsRocq VS Code extension (not included in the image).
RUN opam update && opam install -y vsrocq-language-server && opam clean -a -c -s --logs

# Claude Code keeps its login and settings here, in a Docker volume (see
# devcontainer.json). Creating the folder now, as user rocq, makes a new
# volume start out owned by rocq; the image has no passwordless sudo to fix
# that later.
RUN mkdir -p /home/rocq/.claude

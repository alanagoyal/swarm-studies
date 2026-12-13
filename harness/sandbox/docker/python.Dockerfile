# Local copy of the Baseten Python image, native arm64 (amd64 under emulation is ~20x slower).
# --only-binary picks the newest z3-solver with a linux/arm64 wheel.
#   docker build -f sandbox/docker/python.Dockerfile -t oq-python:local .
FROM python:3.12-slim-bookworm
RUN pip install --no-cache-dir --only-binary=:all: sympy==1.14.0 numpy networkx z3-solver python-sat ortools

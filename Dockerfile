FROM python:3.11-slim

ENV PYTHONDONTWRITEBYTECODE=1 \
    PYTHONUNBUFFERED=1 \
    PORT=8080

RUN useradd --create-home --shell /usr/sbin/nologin appuser
WORKDIR /action
COPY . /action
RUN pip install --no-cache-dir --no-deps -e . && chown -R appuser:appuser /action

USER appuser
EXPOSE 8080

ENTRYPOINT ["python3", "-m", "proofgate.action_runner"]

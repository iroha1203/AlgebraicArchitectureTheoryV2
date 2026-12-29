# Minimal illustrative fixture for cross-domain hardening checks
resource "aws_s3_bucket" "eu_audit" {
  region         = "eu-west-1"
  kms_encrypted  = true
  retention_days = 365
}

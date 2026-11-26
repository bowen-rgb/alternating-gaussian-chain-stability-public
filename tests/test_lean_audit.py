import unittest

from src.check_lean_audit import check_audit


class LeanAuditTest(unittest.TestCase):
    def test_requires_every_declared_theorem_once(self):
        expected = "Chain.one\nChain.two\n"
        one = "'Chain.one' depends on axioms: [propext, Quot.sound]\n"
        two = "'Chain.two' does not depend on any axioms\n"
        self.assertEqual(check_audit(expected, one + two), [])
        self.assertIn("missing: Chain.two", check_audit(expected, one))
        self.assertIn("duplicate: Chain.one", check_audit(expected, one + two + one))
        self.assertIn("extra: Chain.two", check_audit("Chain.one\n", one + two))
        self.assertTrue(check_audit(expected, one.replace("Quot.sound", "sorryAx") + two))

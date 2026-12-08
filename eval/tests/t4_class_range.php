<?php
// vulnerable in general: [A-z] also matches backslash
$a = $_GET['a']; $b = $_GET['b'];
if (!preg_match('/^[A-z]+$/', $a)) { exit; }
$r = $conn->query("SELECT * FROM t WHERE a = '$a' AND b = '" . addslashes($b) . "'");

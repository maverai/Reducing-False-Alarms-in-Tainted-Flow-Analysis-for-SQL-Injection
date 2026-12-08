<?php
// vulnerable: the guard is negated, so the then-branch holds the UNVALIDATED value
$id = $_GET['id'];
if (!is_numeric($id) && $debug) {
  $r = $conn->query("SELECT * FROM t WHERE id = $id");
}

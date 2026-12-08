<?php
// safe: every query below is protected
$id = $_GET['id'];
if (!ctype_digit($id) || strlen($id) > 9) { die('bad'); }
$r = $conn->query("SELECT * FROM t WHERE id = $id");
$n = mysqli_real_escape_string($conn, trim($_POST['n']));
$r = mysqli_query($conn, "SELECT * FROM t WHERE n = '$n' LIMIT " . (int)$_GET['lim']);
$o = in_array($_GET['o'], array('a', 'b')) ? $_GET['o'] : 'a';

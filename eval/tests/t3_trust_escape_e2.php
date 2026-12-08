<?php
// vulnerable: escaped value in an unquoted numeric position (benchmark E2)
$id = $conn->real_escape_string($_GET['id']);
$result = $conn->query("SELECT * FROM users WHERE id = $id");

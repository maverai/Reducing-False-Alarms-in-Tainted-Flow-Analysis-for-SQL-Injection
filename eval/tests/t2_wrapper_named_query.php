<?php
// vulnerable: user-defined wrapper called query()
class DB {
  private $pdo;
  public function query($sql) { return $this->pdo->query($sql); }
}
$db = new DB();
$db->query("SELECT * FROM t WHERE name = '" . $_GET['n'] . "'");

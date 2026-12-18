-- the session and the table of the probes (ValScope's campaigns: CREATE DATABASE, mode drds)
select version();
select @@sql_mode, @@collation_connection, @@collation_server, @@div_precision_increment, @@group_concat_max_len;
show create database p;
drop table if exists t;
create table t (a int, b varchar(10), c decimal(10,2), d double);
show create table t;
insert into t values (1,'a',1.50,2.5),(2,'A ',-1.00,null),(null,'b',0,1e0),(7,null,null,0.5);

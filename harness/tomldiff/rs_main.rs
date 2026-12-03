use std::io::Read;
fn main(){
  let list=std::env::args().nth(1).unwrap();
  let l=std::fs::read_to_string(list).unwrap();
  for p in l.lines(){
    let mut b=Vec::new();
    std::fs::File::open(p).unwrap().read_to_end(&mut b).unwrap();
    let r = match std::str::from_utf8(&b){
      Err(_)=>"N".to_string(),
      Ok(s)=>{
        let s=s.to_string();
        match std::panic::catch_unwind(move||s.parse::<toml::Table>().is_ok()){
          Ok(true)=>"Y".into(),Ok(false)=>"N".into(),Err(_)=>"P".into()}
      }};
    println!("{} {}",p,r);
  }
}

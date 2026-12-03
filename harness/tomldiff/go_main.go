package main
import ("bufio";"fmt";"os";"strings"
 bs "github.com/BurntSushi/toml"
 pl "github.com/pelletier/go-toml/v2")
func yn(e error) string { if e==nil {return "Y"}; return "N" }
func main(){
 f,_:=os.Open(os.Args[1]); sc:=bufio.NewScanner(f)
 for sc.Scan(){ p:=strings.TrimSpace(sc.Text()); b,_:=os.ReadFile(p)
  var a,c map[string]interface{}
  ea:=func() (e error){defer func(){ if r:=recover();r!=nil{e=fmt.Errorf("panic")}}(); _,e=bs.Decode(string(b),&a); return}()
  ec:=func() (e error){defer func(){ if r:=recover();r!=nil{e=fmt.Errorf("panic")}}(); e=pl.Unmarshal(b,&c); return}()
  fmt.Println(p,yn(ea),yn(ec)) }
}

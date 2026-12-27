import Positive
open TraceAudit
#eval do
  for j in [0:6] do
    for h in [0:j/2+1] do
      for r in [0:j+1] do
        let x := row j 0 h r
        IO.println s!"{j} {h} {r} {x.num} {x.den}"

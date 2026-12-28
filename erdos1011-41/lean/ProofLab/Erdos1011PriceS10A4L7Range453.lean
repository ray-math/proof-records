import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range453Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range453Table : List Erdos1011PriceWitness := [
  ⟨453, 1, 8, 6, 40⟩,
  ⟨453, 4, 8, 6, 38⟩,
  ⟨453, 5, 8, 8, 64⟩,
  ⟨453, 64, 8, 8, 40⟩,
  ⟨453, 68, 8, 8, 64⟩,
  ⟨453, 128, 8, 8, 40⟩,
  ⟨453, 129, 8, 8, 64⟩,
  ⟨453, 132, 8, 8, 64⟩,
  ⟨453, 133, 8, 8, 72⟩,
  ⟨453, 192, 6, 8, 64⟩,
  ⟨453, 196, 6, 8, 72⟩,
  ⟨453, 256, 8, 8, 40⟩,
  ⟨453, 257, 8, 8, 64⟩,
  ⟨453, 260, 8, 8, 64⟩,
  ⟨453, 261, 8, 8, 72⟩,
  ⟨453, 320, 6, 8, 64⟩,
  ⟨453, 324, 6, 8, 72⟩,
  ⟨453, 384, 6, 8, 58⟩,
  ⟨453, 385, 6, 8, 64⟩,
  ⟨453, 388, 6, 8, 66⟩,
  ⟨453, 389, 6, 8, 60⟩,
  ⟨453, 448, 6, 8, 62⟩,
  ⟨453, 452, 6, 8, 58⟩,
  ⟨454, 2, 8, 6, 40⟩,
  ⟨454, 4, 8, 8, 40⟩,
  ⟨454, 64, 8, 6, 38⟩,
  ⟨454, 66, 8, 8, 64⟩,
  ⟨454, 68, 8, 8, 64⟩,
  ⟨454, 128, 8, 8, 40⟩,
  ⟨454, 130, 8, 8, 64⟩,
  ⟨454, 132, 6, 8, 64⟩,
  ⟨454, 192, 8, 8, 64⟩,
  ⟨454, 194, 8, 8, 72⟩,
  ⟨454, 196, 6, 8, 72⟩,
  ⟨454, 256, 8, 8, 40⟩,
  ⟨454, 258, 8, 8, 64⟩,
  ⟨454, 260, 6, 8, 64⟩,
  ⟨454, 320, 8, 8, 64⟩,
  ⟨454, 322, 8, 8, 72⟩,
  ⟨454, 324, 6, 8, 72⟩,
  ⟨454, 384, 6, 8, 58⟩,
  ⟨454, 386, 6, 8, 64⟩,
  ⟨454, 388, 6, 8, 62⟩,
  ⟨454, 448, 6, 8, 66⟩,
  ⟨454, 450, 6, 8, 60⟩,
  ⟨454, 452, 6, 8, 58⟩,
  ⟨455, 1, 6, 6, 44⟩,
  ⟨455, 2, 6, 6, 44⟩,
  ⟨455, 4, 6, 6, 44⟩,
  ⟨455, 5, 6, 8, 70⟩,
  ⟨455, 64, 6, 6, 44⟩,
  ⟨455, 66, 6, 8, 70⟩,
  ⟨455, 68, 6, 6, 70⟩,
  ⟨455, 128, 6, 6, 44⟩,
  ⟨455, 129, 6, 8, 68⟩,
  ⟨455, 130, 6, 8, 68⟩,
  ⟨455, 132, 6, 8, 70⟩,
  ⟨455, 133, 6, 8, 82⟩,
  ⟨455, 192, 6, 8, 70⟩,
  ⟨455, 194, 6, 8, 82⟩,
  ⟨455, 196, 6, 8, 84⟩,
  ⟨455, 256, 6, 6, 44⟩,
  ⟨455, 257, 6, 8, 68⟩,
  ⟨455, 258, 6, 8, 68⟩,
  ⟨455, 260, 6, 8, 70⟩,
  ⟨455, 261, 6, 8, 82⟩,
  ⟨455, 320, 6, 8, 70⟩,
  ⟨455, 322, 6, 8, 82⟩,
  ⟨455, 324, 6, 8, 84⟩,
  ⟨455, 384, 6, 8, 68⟩,
  ⟨455, 385, 4, 8, 80⟩,
  ⟨455, 386, 4, 8, 80⟩,
  ⟨455, 388, 6, 8, 82⟩,
  ⟨455, 389, 4, 8, 80⟩,
  ⟨455, 448, 6, 8, 82⟩,
  ⟨455, 450, 4, 8, 80⟩,
  ⟨455, 452, 6, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range453Keys : erdos1011PriceS10A4L7Range453Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range453Domain 453 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range453Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range453Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range453 {R J : Nat}
    (hR : 453 ≤ R ∧ R < 456) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range453Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range453Keys erdos1011PriceS10A4L7Range453Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range453

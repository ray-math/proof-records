import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range453Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range453Table : List Erdos1011PriceWitness := [
  ⟨453, 1, 8, 6, 40⟩,
  ⟨453, 4, 8, 6, 40⟩,
  ⟨453, 5, 8, 8, 64⟩,
  ⟨453, 64, 8, 8, 40⟩,
  ⟨453, 65, 8, 8, 64⟩,
  ⟨453, 68, 8, 8, 64⟩,
  ⟨453, 69, 8, 8, 72⟩,
  ⟨453, 128, 8, 8, 40⟩,
  ⟨453, 129, 8, 8, 64⟩,
  ⟨453, 132, 8, 8, 64⟩,
  ⟨453, 133, 8, 8, 72⟩,
  ⟨453, 192, 8, 8, 64⟩,
  ⟨453, 193, 8, 8, 72⟩,
  ⟨453, 196, 8, 8, 72⟩,
  ⟨453, 197, 8, 8, 64⟩,
  ⟨453, 256, 8, 8, 40⟩,
  ⟨453, 257, 8, 8, 64⟩,
  ⟨453, 260, 8, 8, 64⟩,
  ⟨453, 261, 8, 8, 72⟩,
  ⟨453, 320, 8, 8, 64⟩,
  ⟨453, 321, 8, 8, 72⟩,
  ⟨453, 324, 8, 8, 72⟩,
  ⟨453, 325, 8, 8, 64⟩,
  ⟨453, 384, 8, 8, 64⟩,
  ⟨453, 385, 8, 8, 72⟩,
  ⟨453, 388, 8, 8, 72⟩,
  ⟨453, 389, 8, 8, 64⟩,
  ⟨453, 448, 6, 8, 64⟩,
  ⟨453, 449, 4, 8, 58⟩,
  ⟨453, 452, 4, 8, 58⟩,
  ⟨454, 2, 8, 8, 40⟩,
  ⟨454, 4, 8, 8, 40⟩,
  ⟨454, 64, 8, 8, 40⟩,
  ⟨454, 66, 8, 8, 64⟩,
  ⟨454, 68, 8, 8, 64⟩,
  ⟨454, 128, 8, 8, 40⟩,
  ⟨454, 130, 8, 8, 64⟩,
  ⟨454, 132, 8, 8, 64⟩,
  ⟨454, 192, 8, 8, 64⟩,
  ⟨454, 194, 8, 8, 72⟩,
  ⟨454, 196, 8, 8, 72⟩,
  ⟨454, 256, 8, 8, 40⟩,
  ⟨454, 258, 8, 8, 64⟩,
  ⟨454, 260, 8, 8, 64⟩,
  ⟨454, 320, 8, 8, 64⟩,
  ⟨454, 322, 8, 8, 72⟩,
  ⟨454, 324, 8, 8, 72⟩,
  ⟨454, 384, 8, 8, 64⟩,
  ⟨454, 386, 8, 8, 72⟩,
  ⟨454, 388, 8, 8, 72⟩,
  ⟨454, 448, 6, 8, 68⟩,
  ⟨454, 450, 6, 8, 60⟩,
  ⟨454, 452, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range453Keys : erdos1011PriceS10A4L5Range453Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range453Domain 453 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range453Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range453Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range453 {R J : Nat}
    (hR : 453 ≤ R ∧ R < 455) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range453Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range453Keys erdos1011PriceS10A4L5Range453Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range453

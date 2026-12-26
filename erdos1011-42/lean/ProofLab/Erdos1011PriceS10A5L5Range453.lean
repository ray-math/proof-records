import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range453Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range453Table : List Erdos1011PriceWitness := [
  ⟨453, 1, 10, 6, 48⟩,
  ⟨453, 4, 10, 6, 48⟩,
  ⟨453, 5, 8, 8, 76⟩,
  ⟨453, 64, 8, 10, 50⟩,
  ⟨453, 65, 8, 10, 76⟩,
  ⟨453, 68, 8, 10, 76⟩,
  ⟨453, 69, 8, 10, 86⟩,
  ⟨453, 128, 8, 10, 50⟩,
  ⟨453, 129, 8, 10, 76⟩,
  ⟨453, 132, 8, 10, 76⟩,
  ⟨453, 133, 8, 10, 86⟩,
  ⟨453, 192, 8, 10, 72⟩,
  ⟨453, 193, 8, 10, 82⟩,
  ⟨453, 196, 8, 10, 82⟩,
  ⟨453, 197, 8, 10, 76⟩,
  ⟨453, 256, 8, 10, 50⟩,
  ⟨453, 257, 8, 10, 76⟩,
  ⟨453, 260, 8, 10, 76⟩,
  ⟨453, 261, 8, 10, 86⟩,
  ⟨453, 320, 8, 10, 72⟩,
  ⟨453, 321, 8, 10, 82⟩,
  ⟨453, 324, 8, 10, 82⟩,
  ⟨453, 325, 8, 10, 76⟩,
  ⟨453, 384, 8, 10, 72⟩,
  ⟨453, 385, 8, 10, 82⟩,
  ⟨453, 388, 8, 10, 82⟩,
  ⟨453, 389, 8, 10, 76⟩,
  ⟨453, 448, 6, 10, 70⟩,
  ⟨453, 449, 4, 10, 66⟩,
  ⟨453, 452, 4, 10, 66⟩,
  ⟨453, 453, 0, 10, 50⟩,
  ⟨454, 2, 8, 8, 46⟩,
  ⟨454, 4, 8, 8, 46⟩,
  ⟨454, 64, 8, 8, 46⟩,
  ⟨454, 66, 8, 10, 72⟩,
  ⟨454, 68, 8, 10, 72⟩,
  ⟨454, 128, 8, 8, 46⟩,
  ⟨454, 130, 8, 10, 72⟩,
  ⟨454, 132, 8, 10, 72⟩,
  ⟨454, 192, 8, 10, 70⟩,
  ⟨454, 194, 8, 10, 80⟩,
  ⟨454, 196, 8, 10, 80⟩,
  ⟨454, 256, 8, 8, 46⟩,
  ⟨454, 258, 8, 10, 72⟩,
  ⟨454, 260, 8, 10, 72⟩,
  ⟨454, 320, 8, 10, 70⟩,
  ⟨454, 322, 8, 10, 80⟩,
  ⟨454, 324, 8, 10, 80⟩,
  ⟨454, 384, 8, 10, 70⟩,
  ⟨454, 386, 8, 10, 80⟩,
  ⟨454, 388, 8, 10, 80⟩,
  ⟨454, 448, 6, 10, 74⟩,
  ⟨454, 450, 6, 10, 68⟩,
  ⟨454, 452, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L5Range453Keys : erdos1011PriceS10A5L5Range453Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range453Domain 453 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range453Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range453Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range453 {R J : Nat}
    (hR : 453 ≤ R ∧ R < 455) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range453Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range453Keys erdos1011PriceS10A5L5Range453Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range453

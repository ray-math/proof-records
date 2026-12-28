import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range337Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range337Table : List Erdos1011PriceWitness := [
  ⟨337, 1, 10, 10, 40⟩,
  ⟨337, 16, 10, 10, 40⟩,
  ⟨337, 64, 10, 10, 40⟩,
  ⟨337, 65, 10, 10, 60⟩,
  ⟨337, 80, 10, 10, 60⟩,
  ⟨337, 256, 10, 10, 40⟩,
  ⟨337, 257, 10, 10, 60⟩,
  ⟨337, 272, 10, 10, 60⟩,
  ⟨337, 320, 8, 10, 60⟩,
  ⟨337, 321, 8, 10, 58⟩,
  ⟨337, 336, 8, 10, 58⟩,
  ⟨338, 2, 10, 8, 40⟩,
  ⟨338, 16, 10, 8, 40⟩,
  ⟨338, 18, 10, 10, 60⟩,
  ⟨338, 64, 10, 10, 40⟩,
  ⟨338, 66, 10, 10, 60⟩,
  ⟨338, 80, 10, 10, 60⟩,
  ⟨338, 82, 10, 10, 60⟩,
  ⟨338, 256, 10, 10, 40⟩,
  ⟨338, 258, 10, 10, 60⟩,
  ⟨338, 272, 10, 10, 60⟩,
  ⟨338, 274, 10, 10, 60⟩,
  ⟨338, 320, 8, 10, 56⟩,
  ⟨338, 322, 8, 10, 56⟩,
  ⟨338, 336, 8, 10, 56⟩,
  ⟨338, 338, 0, 10, 40⟩,
  ⟨339, 1, 10, 10, 50⟩,
  ⟨339, 2, 10, 8, 50⟩,
  ⟨339, 16, 10, 8, 50⟩,
  ⟨339, 18, 8, 10, 80⟩,
  ⟨339, 64, 10, 10, 50⟩,
  ⟨339, 65, 8, 10, 76⟩,
  ⟨339, 66, 8, 10, 78⟩,
  ⟨339, 80, 8, 10, 78⟩,
  ⟨339, 82, 8, 10, 86⟩,
  ⟨339, 256, 10, 10, 50⟩,
  ⟨339, 257, 8, 10, 76⟩,
  ⟨339, 258, 8, 10, 78⟩,
  ⟨339, 272, 8, 10, 78⟩,
  ⟨339, 274, 8, 10, 86⟩,
  ⟨339, 320, 8, 10, 76⟩,
  ⟨339, 321, 8, 10, 82⟩,
  ⟨339, 322, 8, 10, 84⟩,
  ⟨339, 336, 8, 10, 84⟩,
  ⟨339, 338, 8, 10, 76⟩,
  ⟨340, 4, 10, 8, 40⟩,
  ⟨340, 16, 10, 8, 40⟩,
  ⟨340, 20, 10, 10, 60⟩,
  ⟨340, 64, 10, 10, 40⟩,
  ⟨340, 68, 10, 10, 60⟩,
  ⟨340, 80, 10, 10, 60⟩,
  ⟨340, 84, 10, 10, 60⟩,
  ⟨340, 256, 10, 10, 40⟩,
  ⟨340, 260, 10, 10, 60⟩,
  ⟨340, 272, 10, 10, 60⟩,
  ⟨340, 276, 10, 10, 60⟩,
  ⟨340, 320, 8, 10, 56⟩,
  ⟨340, 324, 8, 10, 56⟩,
  ⟨340, 336, 8, 10, 56⟩,
  ⟨340, 340, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range337Keys : erdos1011PriceS10A5L5Range337Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range337Domain 337 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range337Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range337Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range337 {R J : Nat}
    (hR : 337 ≤ R ∧ R < 341) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range337Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range337Keys erdos1011PriceS10A5L5Range337Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range337

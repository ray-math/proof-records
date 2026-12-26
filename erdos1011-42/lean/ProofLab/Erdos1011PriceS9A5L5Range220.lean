import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range220Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range220Table : List Erdos1011PriceWitness := [
  ⟨220, 4, 8, 6, 40⟩,
  ⟨220, 8, 8, 8, 40⟩,
  ⟨220, 16, 8, 6, 40⟩,
  ⟨220, 20, 6, 8, 64⟩,
  ⟨220, 64, 8, 8, 40⟩,
  ⟨220, 68, 6, 8, 64⟩,
  ⟨220, 72, 6, 8, 64⟩,
  ⟨220, 80, 6, 8, 64⟩,
  ⟨220, 84, 6, 8, 74⟩,
  ⟨220, 128, 8, 8, 40⟩,
  ⟨220, 132, 6, 8, 64⟩,
  ⟨220, 136, 6, 8, 64⟩,
  ⟨220, 144, 6, 8, 64⟩,
  ⟨220, 148, 6, 8, 74⟩,
  ⟨220, 192, 6, 8, 64⟩,
  ⟨220, 196, 6, 10, 72⟩,
  ⟨220, 200, 6, 10, 70⟩,
  ⟨220, 208, 6, 10, 72⟩,
  ⟨220, 212, 6, 10, 68⟩,
  ⟨221, 1, 6, 4, 44⟩,
  ⟨221, 4, 6, 4, 44⟩,
  ⟨221, 5, 6, 6, 70⟩,
  ⟨221, 8, 6, 6, 44⟩,
  ⟨221, 9, 6, 6, 70⟩,
  ⟨221, 16, 6, 6, 44⟩,
  ⟨221, 20, 6, 6, 70⟩,
  ⟨221, 64, 6, 6, 44⟩,
  ⟨221, 65, 6, 6, 70⟩,
  ⟨221, 68, 6, 6, 70⟩,
  ⟨221, 69, 6, 8, 86⟩,
  ⟨221, 72, 6, 8, 70⟩,
  ⟨221, 73, 5, 8, 86⟩,
  ⟨221, 80, 6, 8, 70⟩,
  ⟨221, 84, 5, 8, 86⟩,
  ⟨221, 128, 6, 6, 44⟩,
  ⟨221, 129, 6, 6, 70⟩,
  ⟨221, 132, 6, 6, 70⟩,
  ⟨221, 133, 6, 8, 86⟩,
  ⟨221, 136, 6, 8, 70⟩,
  ⟨221, 137, 5, 8, 86⟩,
  ⟨221, 144, 6, 8, 70⟩,
  ⟨221, 148, 5, 8, 86⟩,
  ⟨221, 192, 6, 8, 70⟩,
  ⟨221, 193, 4, 8, 86⟩,
  ⟨221, 196, 4, 8, 86⟩,
  ⟨221, 197, 4, 10, 92⟩,
  ⟨221, 200, 4, 10, 80⟩,
  ⟨221, 201, 4, 10, 84⟩,
  ⟨221, 208, 4, 10, 80⟩,
  ⟨221, 212, 4, 10, 84⟩]

theorem erdos1011PriceS9A5L5Range220Keys : erdos1011PriceS9A5L5Range220Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range220Domain 220 2 := by decide +kernel

theorem erdos1011PriceS9A5L5Range220Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range220Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range220 {R J : Nat}
    (hR : 220 ≤ R ∧ R < 222) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range220Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range220Keys erdos1011PriceS9A5L5Range220Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range220

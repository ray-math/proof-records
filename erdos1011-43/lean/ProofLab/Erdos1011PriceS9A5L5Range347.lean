import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range347Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range347Table : List Erdos1011PriceWitness := [
  ⟨347, 1, 6, 6, 44⟩,
  ⟨347, 2, 6, 4, 44⟩,
  ⟨347, 8, 6, 4, 44⟩,
  ⟨347, 9, 6, 6, 70⟩,
  ⟨347, 10, 6, 6, 70⟩,
  ⟨347, 16, 6, 6, 44⟩,
  ⟨347, 18, 6, 6, 70⟩,
  ⟨347, 64, 6, 6, 44⟩,
  ⟨347, 65, 6, 8, 70⟩,
  ⟨347, 66, 6, 6, 70⟩,
  ⟨347, 72, 6, 6, 70⟩,
  ⟨347, 73, 5, 8, 86⟩,
  ⟨347, 74, 6, 8, 86⟩,
  ⟨347, 80, 6, 8, 70⟩,
  ⟨347, 82, 5, 8, 86⟩,
  ⟨347, 256, 6, 6, 44⟩,
  ⟨347, 257, 6, 8, 70⟩,
  ⟨347, 258, 6, 6, 70⟩,
  ⟨347, 264, 6, 6, 70⟩,
  ⟨347, 265, 5, 8, 86⟩,
  ⟨347, 266, 6, 8, 86⟩,
  ⟨347, 272, 6, 8, 70⟩,
  ⟨347, 274, 5, 8, 86⟩,
  ⟨347, 320, 6, 8, 70⟩,
  ⟨347, 321, 4, 10, 80⟩,
  ⟨347, 322, 4, 8, 86⟩,
  ⟨347, 328, 4, 8, 86⟩,
  ⟨347, 329, 4, 10, 84⟩,
  ⟨347, 330, 4, 10, 92⟩,
  ⟨347, 336, 4, 10, 80⟩,
  ⟨347, 338, 4, 10, 84⟩,
  ⟨348, 4, 8, 6, 40⟩,
  ⟨348, 8, 8, 8, 40⟩,
  ⟨348, 16, 8, 6, 40⟩,
  ⟨348, 20, 6, 8, 64⟩,
  ⟨348, 64, 8, 8, 40⟩,
  ⟨348, 68, 6, 8, 64⟩,
  ⟨348, 72, 6, 8, 64⟩,
  ⟨348, 80, 6, 8, 64⟩,
  ⟨348, 84, 6, 8, 74⟩,
  ⟨348, 256, 8, 8, 40⟩,
  ⟨348, 260, 6, 8, 64⟩,
  ⟨348, 264, 6, 8, 64⟩,
  ⟨348, 272, 6, 8, 64⟩,
  ⟨348, 276, 6, 8, 74⟩,
  ⟨348, 320, 6, 8, 64⟩,
  ⟨348, 324, 6, 10, 72⟩,
  ⟨348, 328, 6, 10, 70⟩,
  ⟨348, 336, 6, 10, 72⟩,
  ⟨348, 340, 6, 10, 68⟩]

theorem erdos1011PriceS9A5L5Range347Keys : erdos1011PriceS9A5L5Range347Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range347Domain 347 2 := by decide +kernel

theorem erdos1011PriceS9A5L5Range347Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range347Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range347 {R J : Nat}
    (hR : 347 ≤ R ∧ R < 349) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range347Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range347Keys erdos1011PriceS9A5L5Range347Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range347

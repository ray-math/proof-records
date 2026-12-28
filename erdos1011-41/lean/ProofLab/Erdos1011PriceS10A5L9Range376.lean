import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range376Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range376Table : List Erdos1011PriceWitness := [
  ⟨376, 8, 8, 8, 44⟩,
  ⟨376, 16, 8, 8, 44⟩,
  ⟨376, 32, 8, 8, 44⟩,
  ⟨376, 40, 8, 10, 70⟩,
  ⟨376, 64, 8, 6, 44⟩,
  ⟨376, 72, 8, 8, 68⟩,
  ⟨376, 80, 8, 8, 70⟩,
  ⟨376, 256, 8, 6, 42⟩,
  ⟨376, 264, 8, 8, 68⟩,
  ⟨376, 272, 8, 8, 68⟩,
  ⟨376, 288, 8, 8, 68⟩,
  ⟨376, 296, 8, 10, 80⟩,
  ⟨376, 320, 8, 8, 68⟩,
  ⟨376, 328, 8, 8, 78⟩,
  ⟨376, 336, 8, 10, 80⟩,
  ⟨377, 1, 6, 6, 48⟩,
  ⟨377, 8, 6, 6, 48⟩,
  ⟨377, 9, 6, 8, 72⟩,
  ⟨377, 16, 6, 8, 46⟩,
  ⟨377, 17, 6, 8, 72⟩,
  ⟨377, 32, 6, 8, 46⟩,
  ⟨377, 33, 6, 8, 72⟩,
  ⟨377, 40, 6, 8, 72⟩,
  ⟨377, 41, 6, 8, 88⟩,
  ⟨377, 64, 8, 6, 46⟩,
  ⟨377, 65, 6, 6, 74⟩,
  ⟨377, 72, 6, 6, 74⟩,
  ⟨377, 73, 6, 8, 86⟩,
  ⟨377, 80, 6, 8, 72⟩,
  ⟨377, 81, 6, 8, 88⟩,
  ⟨377, 256, 8, 6, 46⟩,
  ⟨377, 264, 6, 6, 74⟩,
  ⟨377, 272, 6, 8, 72⟩,
  ⟨377, 288, 6, 8, 72⟩,
  ⟨377, 296, 6, 8, 88⟩,
  ⟨377, 320, 6, 6, 76⟩,
  ⟨377, 328, 6, 8, 90⟩,
  ⟨377, 336, 6, 8, 90⟩,
  ⟨378, 2, 8, 4, 50⟩,
  ⟨378, 8, 8, 6, 52⟩,
  ⟨378, 10, 8, 6, 84⟩,
  ⟨378, 16, 8, 8, 52⟩,
  ⟨378, 18, 6, 8, 82⟩,
  ⟨378, 32, 8, 8, 52⟩,
  ⟨378, 34, 6, 8, 82⟩,
  ⟨378, 40, 6, 8, 82⟩,
  ⟨378, 42, 6, 8, 98⟩,
  ⟨378, 64, 8, 6, 52⟩,
  ⟨378, 66, 8, 6, 82⟩,
  ⟨378, 72, 8, 8, 84⟩,
  ⟨378, 74, 8, 8, 100⟩,
  ⟨378, 80, 6, 8, 82⟩,
  ⟨378, 82, 6, 8, 96⟩,
  ⟨378, 256, 8, 4, 50⟩,
  ⟨378, 258, 8, 6, 80⟩,
  ⟨378, 264, 8, 6, 82⟩,
  ⟨378, 266, 8, 6, 100⟩,
  ⟨378, 272, 6, 8, 82⟩,
  ⟨378, 274, 6, 8, 96⟩,
  ⟨378, 288, 6, 8, 82⟩,
  ⟨378, 290, 6, 8, 96⟩,
  ⟨378, 296, 6, 8, 96⟩,
  ⟨378, 298, 6, 8, 102⟩,
  ⟨378, 320, 8, 6, 84⟩,
  ⟨378, 322, 8, 6, 100⟩,
  ⟨378, 328, 8, 8, 100⟩,
  ⟨378, 330, 8, 8, 102⟩,
  ⟨378, 336, 6, 8, 98⟩,
  ⟨378, 338, 6, 8, 102⟩]

theorem erdos1011PriceS10A5L9Range376Keys : erdos1011PriceS10A5L9Range376Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range376Domain 376 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range376Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range376Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range376 {R J : Nat}
    (hR : 376 ≤ R ∧ R < 379) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range376Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range376Keys erdos1011PriceS10A5L9Range376Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range376

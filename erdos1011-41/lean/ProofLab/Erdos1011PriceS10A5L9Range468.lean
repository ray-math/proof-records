import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range468Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range468Table : List Erdos1011PriceWitness := [
  ⟨468, 4, 8, 6, 46⟩,
  ⟨468, 16, 8, 6, 44⟩,
  ⟨468, 20, 8, 6, 70⟩,
  ⟨468, 64, 8, 8, 46⟩,
  ⟨468, 68, 8, 8, 70⟩,
  ⟨468, 80, 8, 8, 70⟩,
  ⟨468, 84, 8, 8, 80⟩,
  ⟨468, 128, 8, 10, 44⟩,
  ⟨468, 132, 8, 10, 70⟩,
  ⟨468, 144, 8, 8, 70⟩,
  ⟨468, 148, 8, 10, 80⟩,
  ⟨468, 256, 8, 8, 46⟩,
  ⟨468, 260, 8, 8, 70⟩,
  ⟨468, 272, 8, 8, 70⟩,
  ⟨468, 276, 8, 8, 78⟩,
  ⟨468, 320, 8, 8, 72⟩,
  ⟨468, 324, 8, 8, 80⟩,
  ⟨468, 336, 8, 8, 82⟩,
  ⟨468, 340, 8, 10, 76⟩,
  ⟨469, 1, 8, 6, 52⟩,
  ⟨469, 4, 8, 4, 50⟩,
  ⟨469, 5, 8, 6, 84⟩,
  ⟨469, 16, 8, 4, 50⟩,
  ⟨469, 17, 8, 6, 82⟩,
  ⟨469, 20, 8, 6, 80⟩,
  ⟨469, 21, 8, 6, 100⟩,
  ⟨469, 64, 8, 6, 52⟩,
  ⟨469, 65, 8, 8, 84⟩,
  ⟨469, 68, 8, 6, 82⟩,
  ⟨469, 69, 8, 8, 100⟩,
  ⟨469, 80, 8, 6, 84⟩,
  ⟨469, 81, 8, 8, 100⟩,
  ⟨469, 84, 8, 6, 100⟩,
  ⟨469, 85, 8, 8, 102⟩,
  ⟨469, 128, 8, 8, 52⟩,
  ⟨469, 129, 6, 8, 82⟩,
  ⟨469, 132, 6, 8, 82⟩,
  ⟨469, 133, 6, 8, 98⟩,
  ⟨469, 144, 6, 8, 82⟩,
  ⟨469, 145, 6, 8, 96⟩,
  ⟨469, 148, 6, 8, 96⟩,
  ⟨469, 149, 6, 8, 102⟩,
  ⟨469, 256, 8, 8, 52⟩,
  ⟨469, 260, 6, 8, 82⟩,
  ⟨469, 272, 6, 8, 82⟩,
  ⟨469, 276, 6, 8, 96⟩,
  ⟨469, 320, 6, 8, 82⟩,
  ⟨469, 324, 6, 8, 96⟩,
  ⟨469, 336, 6, 8, 98⟩,
  ⟨469, 340, 6, 8, 102⟩,
  ⟨470, 2, 8, 6, 50⟩,
  ⟨470, 4, 8, 6, 50⟩,
  ⟨470, 16, 8, 4, 48⟩,
  ⟨470, 18, 6, 6, 80⟩,
  ⟨470, 20, 6, 6, 82⟩,
  ⟨470, 64, 8, 6, 50⟩,
  ⟨470, 66, 6, 8, 80⟩,
  ⟨470, 68, 6, 8, 80⟩,
  ⟨470, 80, 6, 6, 82⟩,
  ⟨470, 82, 6, 8, 94⟩,
  ⟨470, 84, 6, 8, 96⟩,
  ⟨470, 128, 6, 8, 48⟩,
  ⟨470, 130, 6, 8, 74⟩,
  ⟨470, 132, 6, 8, 74⟩,
  ⟨470, 144, 6, 8, 74⟩,
  ⟨470, 146, 6, 8, 88⟩,
  ⟨470, 148, 6, 8, 90⟩,
  ⟨470, 256, 8, 6, 50⟩,
  ⟨470, 258, 6, 8, 82⟩,
  ⟨470, 260, 6, 8, 80⟩,
  ⟨470, 272, 6, 6, 80⟩,
  ⟨470, 274, 6, 8, 96⟩,
  ⟨470, 276, 6, 8, 94⟩,
  ⟨470, 320, 6, 8, 80⟩,
  ⟨470, 322, 6, 8, 96⟩,
  ⟨470, 324, 6, 8, 92⟩,
  ⟨470, 336, 6, 8, 94⟩,
  ⟨470, 338, 6, 8, 100⟩,
  ⟨470, 340, 6, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range468Keys : erdos1011PriceS10A5L9Range468Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range468Domain 468 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range468Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range468Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range468 {R J : Nat}
    (hR : 468 ≤ R ∧ R < 471) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range468Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range468Keys erdos1011PriceS10A5L9Range468Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range468

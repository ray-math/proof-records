import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range189Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range189Table : List Erdos1011PriceWitness := [
  ⟨189, 1, 8, 4, 50⟩,
  ⟨189, 4, 8, 6, 52⟩,
  ⟨189, 5, 8, 6, 84⟩,
  ⟨189, 8, 8, 8, 52⟩,
  ⟨189, 9, 6, 8, 82⟩,
  ⟨189, 16, 8, 8, 52⟩,
  ⟨189, 17, 6, 8, 82⟩,
  ⟨189, 20, 6, 8, 82⟩,
  ⟨189, 21, 6, 8, 98⟩,
  ⟨189, 32, 8, 6, 52⟩,
  ⟨189, 33, 8, 6, 82⟩,
  ⟨189, 36, 8, 8, 84⟩,
  ⟨189, 37, 8, 8, 100⟩,
  ⟨189, 40, 6, 8, 82⟩,
  ⟨189, 41, 6, 8, 96⟩,
  ⟨189, 128, 8, 4, 50⟩,
  ⟨189, 129, 8, 6, 80⟩,
  ⟨189, 132, 8, 6, 82⟩,
  ⟨189, 133, 8, 6, 100⟩,
  ⟨189, 136, 6, 8, 82⟩,
  ⟨189, 137, 6, 8, 96⟩,
  ⟨189, 144, 6, 8, 82⟩,
  ⟨189, 145, 6, 8, 96⟩,
  ⟨189, 148, 6, 8, 96⟩,
  ⟨189, 149, 6, 8, 102⟩,
  ⟨189, 160, 8, 6, 84⟩,
  ⟨189, 161, 8, 6, 100⟩,
  ⟨189, 164, 8, 8, 100⟩,
  ⟨189, 165, 8, 8, 102⟩,
  ⟨189, 168, 6, 8, 98⟩,
  ⟨189, 169, 6, 8, 102⟩,
  ⟨190, 2, 8, 6, 48⟩,
  ⟨190, 4, 6, 8, 48⟩,
  ⟨190, 8, 6, 8, 48⟩,
  ⟨190, 10, 6, 8, 74⟩,
  ⟨190, 16, 6, 8, 48⟩,
  ⟨190, 18, 6, 8, 74⟩,
  ⟨190, 20, 6, 8, 74⟩,
  ⟨190, 32, 8, 6, 46⟩,
  ⟨190, 34, 6, 6, 76⟩,
  ⟨190, 36, 6, 8, 74⟩,
  ⟨190, 40, 6, 8, 74⟩,
  ⟨190, 42, 6, 8, 90⟩,
  ⟨190, 128, 8, 4, 46⟩,
  ⟨190, 130, 6, 6, 74⟩,
  ⟨190, 132, 6, 8, 74⟩,
  ⟨190, 136, 6, 8, 74⟩,
  ⟨190, 138, 6, 8, 88⟩,
  ⟨190, 144, 6, 8, 74⟩,
  ⟨190, 146, 6, 8, 88⟩,
  ⟨190, 148, 6, 8, 90⟩,
  ⟨190, 160, 6, 6, 76⟩,
  ⟨190, 162, 6, 8, 90⟩,
  ⟨190, 164, 6, 8, 90⟩,
  ⟨190, 168, 6, 8, 90⟩,
  ⟨190, 170, 6, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range189Keys : erdos1011PriceS10A5L9Range189Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range189Domain 189 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range189Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range189Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range189 {R J : Nat}
    (hR : 189 ≤ R ∧ R < 191) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range189Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range189Keys erdos1011PriceS10A5L9Range189Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range189

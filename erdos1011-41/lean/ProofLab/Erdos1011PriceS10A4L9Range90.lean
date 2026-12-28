import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range90Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range90Table : List Erdos1011PriceWitness := [
  ⟨90, 2, 8, 8, 32⟩,
  ⟨90, 8, 8, 8, 32⟩,
  ⟨90, 10, 8, 8, 48⟩,
  ⟨90, 16, 8, 8, 32⟩,
  ⟨90, 18, 8, 8, 48⟩,
  ⟨90, 64, 8, 8, 32⟩,
  ⟨90, 66, 8, 8, 48⟩,
  ⟨90, 72, 8, 8, 48⟩,
  ⟨90, 74, 8, 8, 48⟩,
  ⟨90, 80, 8, 8, 48⟩,
  ⟨90, 82, 8, 8, 48⟩,
  ⟨91, 1, 8, 8, 40⟩,
  ⟨91, 2, 8, 8, 40⟩,
  ⟨91, 8, 8, 8, 40⟩,
  ⟨91, 9, 6, 8, 62⟩,
  ⟨91, 10, 8, 8, 64⟩,
  ⟨91, 16, 8, 8, 40⟩,
  ⟨91, 17, 6, 8, 62⟩,
  ⟨91, 18, 8, 8, 64⟩,
  ⟨91, 64, 8, 6, 40⟩,
  ⟨91, 65, 6, 8, 64⟩,
  ⟨91, 66, 8, 8, 64⟩,
  ⟨91, 72, 8, 8, 64⟩,
  ⟨91, 73, 6, 8, 68⟩,
  ⟨91, 74, 6, 8, 72⟩,
  ⟨91, 80, 8, 8, 64⟩,
  ⟨91, 81, 6, 8, 68⟩,
  ⟨91, 82, 6, 8, 72⟩,
  ⟨92, 4, 8, 8, 32⟩,
  ⟨92, 8, 8, 8, 32⟩,
  ⟨92, 16, 8, 8, 32⟩,
  ⟨92, 20, 8, 8, 48⟩,
  ⟨92, 64, 8, 6, 32⟩,
  ⟨92, 68, 8, 8, 48⟩,
  ⟨92, 72, 8, 8, 48⟩,
  ⟨92, 80, 8, 8, 48⟩,
  ⟨92, 84, 8, 8, 48⟩,
  ⟨93, 1, 8, 6, 40⟩,
  ⟨93, 4, 8, 8, 40⟩,
  ⟨93, 5, 8, 8, 64⟩,
  ⟨93, 8, 8, 8, 40⟩,
  ⟨93, 9, 6, 8, 62⟩,
  ⟨93, 16, 8, 8, 40⟩,
  ⟨93, 17, 8, 8, 64⟩,
  ⟨93, 20, 8, 8, 64⟩,
  ⟨93, 21, 8, 8, 72⟩,
  ⟨93, 64, 8, 6, 40⟩,
  ⟨93, 65, 8, 6, 64⟩,
  ⟨93, 68, 8, 8, 64⟩,
  ⟨93, 69, 8, 8, 72⟩,
  ⟨93, 72, 6, 8, 62⟩,
  ⟨93, 73, 6, 8, 68⟩,
  ⟨93, 80, 8, 8, 64⟩,
  ⟨93, 81, 8, 8, 72⟩,
  ⟨93, 84, 8, 8, 72⟩,
  ⟨93, 85, 8, 8, 64⟩,
  ⟨94, 2, 8, 8, 40⟩,
  ⟨94, 4, 8, 8, 40⟩,
  ⟨94, 8, 8, 8, 40⟩,
  ⟨94, 10, 6, 8, 64⟩,
  ⟨94, 16, 8, 6, 40⟩,
  ⟨94, 18, 8, 8, 64⟩,
  ⟨94, 20, 8, 8, 64⟩,
  ⟨94, 64, 8, 6, 38⟩,
  ⟨94, 66, 8, 8, 64⟩,
  ⟨94, 68, 8, 8, 64⟩,
  ⟨94, 72, 8, 8, 64⟩,
  ⟨94, 74, 6, 8, 72⟩,
  ⟨94, 80, 8, 8, 64⟩,
  ⟨94, 82, 8, 8, 72⟩,
  ⟨94, 84, 8, 8, 72⟩]

theorem erdos1011PriceS10A4L9Range90Keys : erdos1011PriceS10A4L9Range90Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range90Domain 90 5 := by decide +kernel

theorem erdos1011PriceS10A4L9Range90Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range90Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range90 {R J : Nat}
    (hR : 90 ≤ R ∧ R < 95) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range90Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range90Keys erdos1011PriceS10A4L9Range90Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range90

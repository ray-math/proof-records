import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range189Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range189Table : List Erdos1011PriceWitness := [
  ⟨189, 1, 8, 6, 48⟩,
  ⟨189, 4, 8, 6, 48⟩,
  ⟨189, 5, 8, 8, 80⟩,
  ⟨189, 8, 8, 8, 48⟩,
  ⟨189, 9, 8, 8, 80⟩,
  ⟨189, 16, 8, 8, 48⟩,
  ⟨189, 20, 8, 8, 80⟩,
  ⟨189, 32, 8, 8, 48⟩,
  ⟨189, 33, 8, 8, 80⟩,
  ⟨189, 36, 8, 8, 80⟩,
  ⟨189, 37, 8, 8, 96⟩,
  ⟨189, 40, 8, 8, 80⟩,
  ⟨189, 41, 6, 8, 96⟩,
  ⟨189, 48, 8, 8, 80⟩,
  ⟨189, 52, 6, 8, 96⟩,
  ⟨189, 128, 8, 8, 48⟩,
  ⟨189, 129, 8, 8, 80⟩,
  ⟨189, 132, 8, 8, 80⟩,
  ⟨189, 133, 8, 8, 96⟩,
  ⟨189, 136, 8, 8, 80⟩,
  ⟨189, 137, 6, 8, 96⟩,
  ⟨189, 144, 8, 8, 80⟩,
  ⟨189, 148, 6, 8, 96⟩,
  ⟨189, 160, 8, 8, 80⟩,
  ⟨189, 161, 6, 8, 96⟩,
  ⟨189, 164, 6, 8, 96⟩,
  ⟨189, 165, 6, 8, 96⟩,
  ⟨189, 168, 6, 8, 90⟩,
  ⟨189, 169, 6, 8, 90⟩,
  ⟨189, 176, 6, 8, 90⟩,
  ⟨189, 180, 6, 8, 90⟩,
  ⟨190, 2, 8, 6, 48⟩,
  ⟨190, 4, 8, 8, 48⟩,
  ⟨190, 8, 8, 8, 48⟩,
  ⟨190, 10, 8, 8, 80⟩,
  ⟨190, 16, 8, 6, 48⟩,
  ⟨190, 18, 8, 8, 80⟩,
  ⟨190, 20, 8, 8, 80⟩,
  ⟨190, 32, 8, 8, 48⟩,
  ⟨190, 34, 8, 8, 80⟩,
  ⟨190, 36, 8, 8, 80⟩,
  ⟨190, 40, 8, 8, 80⟩,
  ⟨190, 42, 6, 8, 96⟩,
  ⟨190, 48, 8, 8, 80⟩,
  ⟨190, 50, 8, 8, 96⟩,
  ⟨190, 52, 6, 8, 96⟩,
  ⟨190, 128, 8, 8, 48⟩,
  ⟨190, 130, 8, 8, 80⟩,
  ⟨190, 132, 8, 8, 80⟩,
  ⟨190, 136, 8, 8, 80⟩,
  ⟨190, 138, 6, 8, 96⟩,
  ⟨190, 144, 8, 8, 80⟩,
  ⟨190, 146, 8, 8, 96⟩,
  ⟨190, 148, 6, 8, 96⟩,
  ⟨190, 160, 8, 8, 80⟩,
  ⟨190, 162, 6, 8, 96⟩,
  ⟨190, 164, 6, 8, 90⟩,
  ⟨190, 168, 6, 8, 90⟩,
  ⟨190, 170, 6, 8, 90⟩,
  ⟨190, 176, 6, 8, 96⟩,
  ⟨190, 178, 6, 8, 96⟩,
  ⟨190, 180, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range189Keys : erdos1011PriceS10A4L5Range189Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range189Domain 189 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range189Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range189Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range189 {R J : Nat}
    (hR : 189 ≤ R ∧ R < 191) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range189Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range189Keys erdos1011PriceS10A4L5Range189Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range189

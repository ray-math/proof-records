import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range813Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range813Table : List Erdos1011PriceWitness := [
  ⟨813, 1, 8, 4, 46⟩,
  ⟨813, 4, 8, 6, 48⟩,
  ⟨813, 5, 8, 6, 80⟩,
  ⟨813, 8, 8, 6, 48⟩,
  ⟨813, 9, 8, 6, 80⟩,
  ⟨813, 32, 8, 8, 48⟩,
  ⟨813, 33, 8, 8, 80⟩,
  ⟨813, 36, 8, 8, 80⟩,
  ⟨813, 37, 6, 8, 96⟩,
  ⟨813, 40, 8, 8, 80⟩,
  ⟨813, 41, 6, 8, 96⟩,
  ⟨813, 256, 8, 8, 48⟩,
  ⟨813, 257, 8, 8, 80⟩,
  ⟨813, 260, 8, 8, 80⟩,
  ⟨813, 261, 6, 8, 96⟩,
  ⟨813, 264, 8, 8, 80⟩,
  ⟨813, 265, 6, 8, 96⟩,
  ⟨813, 288, 6, 8, 76⟩,
  ⟨813, 289, 6, 8, 90⟩,
  ⟨813, 292, 6, 8, 88⟩,
  ⟨813, 293, 6, 8, 90⟩,
  ⟨813, 296, 6, 8, 88⟩,
  ⟨813, 297, 6, 8, 90⟩,
  ⟨813, 512, 8, 8, 48⟩,
  ⟨813, 513, 8, 8, 80⟩,
  ⟨813, 516, 8, 8, 80⟩,
  ⟨813, 517, 6, 8, 96⟩,
  ⟨813, 520, 8, 8, 80⟩,
  ⟨813, 521, 6, 8, 96⟩,
  ⟨813, 544, 6, 8, 76⟩,
  ⟨813, 545, 6, 8, 90⟩,
  ⟨813, 548, 6, 8, 88⟩,
  ⟨813, 549, 6, 8, 90⟩,
  ⟨813, 552, 6, 8, 88⟩,
  ⟨813, 553, 6, 8, 90⟩,
  ⟨813, 768, 6, 8, 76⟩,
  ⟨813, 769, 6, 8, 90⟩,
  ⟨813, 772, 6, 8, 88⟩,
  ⟨813, 773, 6, 8, 90⟩,
  ⟨813, 776, 6, 8, 88⟩,
  ⟨813, 777, 6, 8, 90⟩,
  ⟨813, 800, 4, 8, 82⟩,
  ⟨813, 801, 4, 8, 84⟩,
  ⟨813, 804, 4, 8, 76⟩,
  ⟨813, 808, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range813Keys : erdos1011PriceS10A4L5Range813Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range813Domain 813 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range813Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range813Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range813 {R J : Nat}
    (hR : 813 ≤ R ∧ R < 814) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range813Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range813Keys erdos1011PriceS10A4L5Range813Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range813

import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range686Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range686Table : List Erdos1011PriceWitness := [
  ⟨686, 2, 8, 6, 48⟩,
  ⟨686, 4, 8, 8, 48⟩,
  ⟨686, 8, 8, 6, 48⟩,
  ⟨686, 10, 6, 8, 80⟩,
  ⟨686, 32, 8, 8, 48⟩,
  ⟨686, 34, 6, 8, 78⟩,
  ⟨686, 36, 6, 8, 76⟩,
  ⟨686, 40, 6, 8, 78⟩,
  ⟨686, 42, 6, 8, 90⟩,
  ⟨686, 128, 8, 8, 48⟩,
  ⟨686, 130, 6, 8, 78⟩,
  ⟨686, 132, 6, 8, 76⟩,
  ⟨686, 136, 6, 8, 78⟩,
  ⟨686, 138, 6, 8, 90⟩,
  ⟨686, 160, 6, 8, 76⟩,
  ⟨686, 162, 6, 8, 88⟩,
  ⟨686, 164, 6, 8, 86⟩,
  ⟨686, 168, 6, 8, 88⟩,
  ⟨686, 170, 6, 8, 88⟩,
  ⟨686, 512, 8, 8, 48⟩,
  ⟨686, 514, 6, 8, 78⟩,
  ⟨686, 516, 6, 8, 76⟩,
  ⟨686, 520, 6, 8, 78⟩,
  ⟨686, 522, 6, 8, 90⟩,
  ⟨686, 544, 6, 8, 76⟩,
  ⟨686, 546, 6, 8, 88⟩,
  ⟨686, 548, 6, 8, 86⟩,
  ⟨686, 552, 6, 8, 88⟩,
  ⟨686, 554, 6, 8, 88⟩,
  ⟨686, 640, 6, 8, 76⟩,
  ⟨686, 642, 6, 8, 88⟩,
  ⟨686, 644, 6, 8, 86⟩,
  ⟨686, 648, 6, 8, 88⟩,
  ⟨686, 650, 6, 8, 88⟩,
  ⟨686, 672, 6, 8, 86⟩,
  ⟨686, 674, 6, 8, 86⟩,
  ⟨686, 676, 4, 8, 84⟩,
  ⟨686, 680, 6, 8, 86⟩]

theorem erdos1011PriceS10A4L5Range686Keys : erdos1011PriceS10A4L5Range686Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range686Domain 686 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range686Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range686Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range686 {R J : Nat}
    (hR : 686 ≤ R ∧ R < 687) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range686Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range686Keys erdos1011PriceS10A4L5Range686Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range686

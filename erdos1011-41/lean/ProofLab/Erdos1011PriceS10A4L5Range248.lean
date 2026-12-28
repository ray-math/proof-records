import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range248Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range248Table : List Erdos1011PriceWitness := [
  ⟨248, 8, 8, 8, 40⟩,
  ⟨248, 16, 8, 8, 40⟩,
  ⟨248, 32, 8, 8, 40⟩,
  ⟨248, 40, 8, 8, 64⟩,
  ⟨248, 48, 8, 8, 64⟩,
  ⟨248, 64, 8, 8, 40⟩,
  ⟨248, 72, 8, 8, 64⟩,
  ⟨248, 80, 8, 8, 64⟩,
  ⟨248, 96, 8, 8, 64⟩,
  ⟨248, 104, 8, 8, 72⟩,
  ⟨248, 112, 8, 8, 72⟩,
  ⟨248, 128, 8, 8, 40⟩,
  ⟨248, 136, 8, 8, 64⟩,
  ⟨248, 144, 8, 8, 64⟩,
  ⟨248, 160, 8, 8, 64⟩,
  ⟨248, 168, 8, 8, 72⟩,
  ⟨248, 176, 8, 8, 72⟩,
  ⟨248, 192, 8, 8, 64⟩,
  ⟨248, 200, 8, 8, 72⟩,
  ⟨248, 208, 8, 8, 72⟩,
  ⟨248, 224, 6, 8, 68⟩,
  ⟨248, 232, 6, 8, 60⟩,
  ⟨248, 240, 6, 8, 60⟩,
  ⟨249, 1, 8, 6, 48⟩,
  ⟨249, 8, 8, 6, 48⟩,
  ⟨249, 9, 6, 8, 80⟩,
  ⟨249, 16, 8, 8, 48⟩,
  ⟨249, 32, 8, 8, 48⟩,
  ⟨249, 33, 6, 8, 78⟩,
  ⟨249, 40, 6, 8, 78⟩,
  ⟨249, 41, 6, 8, 90⟩,
  ⟨249, 48, 6, 8, 76⟩,
  ⟨249, 64, 8, 8, 48⟩,
  ⟨249, 65, 6, 8, 78⟩,
  ⟨249, 72, 6, 8, 78⟩,
  ⟨249, 73, 6, 8, 90⟩,
  ⟨249, 80, 6, 8, 76⟩,
  ⟨249, 96, 6, 8, 76⟩,
  ⟨249, 97, 6, 8, 88⟩,
  ⟨249, 104, 6, 8, 88⟩,
  ⟨249, 105, 6, 8, 88⟩,
  ⟨249, 112, 6, 8, 86⟩,
  ⟨249, 128, 8, 8, 48⟩,
  ⟨249, 129, 6, 8, 78⟩,
  ⟨249, 136, 6, 8, 78⟩,
  ⟨249, 137, 6, 8, 90⟩,
  ⟨249, 144, 6, 8, 76⟩,
  ⟨249, 160, 6, 8, 76⟩,
  ⟨249, 161, 6, 8, 88⟩,
  ⟨249, 168, 6, 8, 88⟩,
  ⟨249, 169, 6, 8, 88⟩,
  ⟨249, 176, 6, 8, 86⟩,
  ⟨249, 192, 6, 8, 76⟩,
  ⟨249, 193, 6, 8, 88⟩,
  ⟨249, 200, 6, 8, 88⟩,
  ⟨249, 201, 6, 8, 88⟩,
  ⟨249, 208, 6, 8, 86⟩,
  ⟨249, 224, 6, 8, 86⟩,
  ⟨249, 225, 6, 8, 86⟩,
  ⟨249, 232, 6, 8, 86⟩,
  ⟨249, 240, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range248Keys : erdos1011PriceS10A4L5Range248Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range248Domain 248 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range248Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range248Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range248 {R J : Nat}
    (hR : 248 ≤ R ∧ R < 250) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range248Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range248Keys erdos1011PriceS10A4L5Range248Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range248

import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range231Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range231Table : List Erdos1011PriceWitness := [
  ⟨231, 1, 8, 6, 48⟩,
  ⟨231, 2, 8, 8, 48⟩,
  ⟨231, 4, 8, 6, 48⟩,
  ⟨231, 5, 6, 8, 80⟩,
  ⟨231, 32, 8, 8, 48⟩,
  ⟨231, 33, 6, 8, 78⟩,
  ⟨231, 34, 6, 8, 76⟩,
  ⟨231, 36, 6, 8, 78⟩,
  ⟨231, 37, 6, 8, 90⟩,
  ⟨231, 64, 8, 8, 48⟩,
  ⟨231, 65, 6, 8, 78⟩,
  ⟨231, 66, 6, 8, 76⟩,
  ⟨231, 68, 6, 8, 78⟩,
  ⟨231, 69, 6, 8, 90⟩,
  ⟨231, 96, 6, 8, 76⟩,
  ⟨231, 97, 6, 8, 88⟩,
  ⟨231, 98, 6, 8, 86⟩,
  ⟨231, 100, 6, 8, 88⟩,
  ⟨231, 101, 6, 8, 88⟩,
  ⟨231, 128, 8, 8, 48⟩,
  ⟨231, 129, 6, 8, 78⟩,
  ⟨231, 130, 6, 8, 76⟩,
  ⟨231, 132, 6, 8, 78⟩,
  ⟨231, 133, 6, 8, 90⟩,
  ⟨231, 160, 6, 8, 76⟩,
  ⟨231, 161, 6, 8, 88⟩,
  ⟨231, 162, 6, 8, 86⟩,
  ⟨231, 164, 6, 8, 88⟩,
  ⟨231, 165, 6, 8, 88⟩,
  ⟨231, 192, 6, 8, 76⟩,
  ⟨231, 193, 6, 8, 88⟩,
  ⟨231, 194, 6, 8, 86⟩,
  ⟨231, 196, 6, 8, 88⟩,
  ⟨231, 197, 6, 8, 88⟩,
  ⟨231, 224, 6, 8, 86⟩,
  ⟨231, 225, 6, 8, 86⟩,
  ⟨231, 226, 4, 8, 84⟩,
  ⟨231, 228, 6, 8, 86⟩,
  ⟨232, 8, 8, 8, 32⟩,
  ⟨232, 32, 8, 8, 32⟩,
  ⟨232, 40, 8, 8, 48⟩,
  ⟨232, 64, 8, 8, 32⟩,
  ⟨232, 72, 8, 8, 48⟩,
  ⟨232, 96, 8, 8, 48⟩,
  ⟨232, 104, 8, 8, 48⟩,
  ⟨232, 128, 8, 8, 32⟩,
  ⟨232, 136, 8, 8, 48⟩,
  ⟨232, 160, 8, 8, 48⟩,
  ⟨232, 168, 8, 8, 48⟩,
  ⟨232, 192, 8, 8, 48⟩,
  ⟨232, 200, 8, 8, 48⟩,
  ⟨232, 224, 6, 8, 46⟩,
  ⟨232, 232, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range231Keys : erdos1011PriceS10A4L5Range231Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range231Domain 231 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range231Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range231Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range231 {R J : Nat}
    (hR : 231 ≤ R ∧ R < 233) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range231Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range231Keys erdos1011PriceS10A4L5Range231Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range231

import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range238Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range238Table : List Erdos1011PriceWitness := [
  ⟨238, 2, 8, 6, 48⟩,
  ⟨238, 4, 8, 8, 48⟩,
  ⟨238, 8, 8, 6, 48⟩,
  ⟨238, 10, 6, 8, 80⟩,
  ⟨238, 32, 8, 8, 48⟩,
  ⟨238, 34, 6, 8, 78⟩,
  ⟨238, 36, 6, 8, 76⟩,
  ⟨238, 40, 6, 8, 78⟩,
  ⟨238, 42, 6, 8, 90⟩,
  ⟨238, 64, 8, 8, 48⟩,
  ⟨238, 66, 6, 8, 78⟩,
  ⟨238, 68, 6, 8, 76⟩,
  ⟨238, 72, 6, 8, 78⟩,
  ⟨238, 74, 6, 8, 90⟩,
  ⟨238, 96, 6, 8, 76⟩,
  ⟨238, 98, 6, 8, 88⟩,
  ⟨238, 100, 6, 8, 86⟩,
  ⟨238, 104, 6, 8, 88⟩,
  ⟨238, 106, 6, 8, 88⟩,
  ⟨238, 128, 8, 8, 48⟩,
  ⟨238, 130, 6, 8, 78⟩,
  ⟨238, 132, 6, 8, 76⟩,
  ⟨238, 136, 6, 8, 78⟩,
  ⟨238, 138, 6, 8, 90⟩,
  ⟨238, 160, 6, 8, 76⟩,
  ⟨238, 162, 6, 8, 88⟩,
  ⟨238, 164, 6, 8, 86⟩,
  ⟨238, 168, 6, 8, 88⟩,
  ⟨238, 170, 6, 8, 88⟩,
  ⟨238, 192, 6, 8, 76⟩,
  ⟨238, 194, 6, 8, 88⟩,
  ⟨238, 196, 6, 8, 86⟩,
  ⟨238, 200, 6, 8, 88⟩,
  ⟨238, 202, 6, 8, 88⟩,
  ⟨238, 224, 6, 8, 86⟩,
  ⟨238, 226, 6, 8, 86⟩,
  ⟨238, 228, 4, 8, 84⟩,
  ⟨238, 232, 6, 8, 86⟩]

theorem erdos1011PriceS10A4L5Range238Keys : erdos1011PriceS10A4L5Range238Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range238Domain 238 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range238Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range238Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range238 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 239) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range238Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range238Keys erdos1011PriceS10A4L5Range238Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range238

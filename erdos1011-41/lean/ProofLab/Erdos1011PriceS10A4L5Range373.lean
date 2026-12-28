import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range373Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range373Table : List Erdos1011PriceWitness := [
  ⟨373, 1, 8, 6, 48⟩,
  ⟨373, 4, 8, 4, 46⟩,
  ⟨373, 5, 8, 6, 80⟩,
  ⟨373, 16, 8, 6, 48⟩,
  ⟨373, 20, 8, 6, 80⟩,
  ⟨373, 32, 8, 8, 48⟩,
  ⟨373, 33, 8, 8, 80⟩,
  ⟨373, 36, 8, 8, 80⟩,
  ⟨373, 37, 6, 8, 96⟩,
  ⟨373, 48, 8, 8, 80⟩,
  ⟨373, 52, 6, 8, 96⟩,
  ⟨373, 64, 8, 8, 48⟩,
  ⟨373, 65, 8, 8, 80⟩,
  ⟨373, 68, 8, 8, 80⟩,
  ⟨373, 69, 6, 8, 96⟩,
  ⟨373, 80, 8, 8, 80⟩,
  ⟨373, 84, 6, 8, 96⟩,
  ⟨373, 96, 6, 8, 76⟩,
  ⟨373, 97, 6, 8, 88⟩,
  ⟨373, 100, 6, 8, 90⟩,
  ⟨373, 101, 6, 8, 90⟩,
  ⟨373, 112, 6, 8, 88⟩,
  ⟨373, 116, 6, 8, 90⟩,
  ⟨373, 256, 8, 8, 48⟩,
  ⟨373, 257, 8, 8, 80⟩,
  ⟨373, 260, 8, 8, 80⟩,
  ⟨373, 261, 6, 8, 96⟩,
  ⟨373, 272, 8, 8, 80⟩,
  ⟨373, 276, 6, 8, 96⟩,
  ⟨373, 288, 6, 8, 76⟩,
  ⟨373, 289, 6, 8, 88⟩,
  ⟨373, 292, 6, 8, 90⟩,
  ⟨373, 293, 6, 8, 90⟩,
  ⟨373, 304, 6, 8, 88⟩,
  ⟨373, 308, 6, 8, 90⟩,
  ⟨373, 320, 6, 8, 76⟩,
  ⟨373, 321, 6, 8, 88⟩,
  ⟨373, 324, 6, 8, 90⟩,
  ⟨373, 325, 6, 8, 90⟩,
  ⟨373, 336, 6, 8, 88⟩,
  ⟨373, 340, 6, 8, 90⟩,
  ⟨373, 352, 4, 8, 82⟩,
  ⟨373, 353, 4, 8, 76⟩,
  ⟨373, 356, 4, 8, 84⟩,
  ⟨373, 368, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range373Keys : erdos1011PriceS10A4L5Range373Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range373Domain 373 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range373Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range373Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range373 {R J : Nat}
    (hR : 373 ≤ R ∧ R < 374) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range373Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range373Keys erdos1011PriceS10A4L5Range373Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range373

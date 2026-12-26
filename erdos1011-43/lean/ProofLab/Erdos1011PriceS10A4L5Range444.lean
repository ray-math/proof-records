import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range444Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range444Table : List Erdos1011PriceWitness := [
  ⟨444, 4, 8, 6, 48⟩,
  ⟨444, 8, 8, 8, 48⟩,
  ⟨444, 16, 8, 6, 48⟩,
  ⟨444, 20, 6, 8, 80⟩,
  ⟨444, 32, 8, 8, 48⟩,
  ⟨444, 36, 6, 8, 78⟩,
  ⟨444, 40, 6, 8, 76⟩,
  ⟨444, 48, 6, 8, 78⟩,
  ⟨444, 52, 6, 8, 90⟩,
  ⟨444, 128, 8, 8, 48⟩,
  ⟨444, 132, 6, 8, 78⟩,
  ⟨444, 136, 6, 8, 76⟩,
  ⟨444, 144, 6, 8, 78⟩,
  ⟨444, 148, 6, 8, 90⟩,
  ⟨444, 160, 6, 8, 76⟩,
  ⟨444, 164, 6, 8, 88⟩,
  ⟨444, 168, 6, 8, 86⟩,
  ⟨444, 176, 6, 8, 88⟩,
  ⟨444, 180, 6, 8, 88⟩,
  ⟨444, 256, 8, 8, 48⟩,
  ⟨444, 260, 6, 8, 78⟩,
  ⟨444, 264, 6, 8, 76⟩,
  ⟨444, 272, 6, 8, 78⟩,
  ⟨444, 276, 6, 8, 90⟩,
  ⟨444, 288, 6, 8, 76⟩,
  ⟨444, 292, 6, 8, 88⟩,
  ⟨444, 296, 6, 8, 86⟩,
  ⟨444, 304, 6, 8, 88⟩,
  ⟨444, 308, 6, 8, 88⟩,
  ⟨444, 384, 6, 8, 76⟩,
  ⟨444, 388, 6, 8, 88⟩,
  ⟨444, 392, 6, 8, 86⟩,
  ⟨444, 400, 6, 8, 88⟩,
  ⟨444, 404, 6, 8, 88⟩,
  ⟨444, 416, 6, 8, 86⟩,
  ⟨444, 420, 6, 8, 86⟩,
  ⟨444, 424, 4, 8, 84⟩,
  ⟨444, 432, 6, 8, 86⟩]

theorem erdos1011PriceS10A4L5Range444Keys : erdos1011PriceS10A4L5Range444Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range444Domain 444 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range444Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range444Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range444 {R J : Nat}
    (hR : 444 ≤ R ∧ R < 445) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range444Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range444Keys erdos1011PriceS10A4L5Range444Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range444

import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range413Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range413Table : List Erdos1011PriceWitness := [
  ⟨413, 1, 8, 6, 48⟩,
  ⟨413, 4, 8, 6, 48⟩,
  ⟨413, 5, 8, 8, 80⟩,
  ⟨413, 8, 8, 8, 48⟩,
  ⟨413, 9, 8, 8, 80⟩,
  ⟨413, 16, 8, 8, 48⟩,
  ⟨413, 20, 8, 8, 80⟩,
  ⟨413, 128, 8, 8, 48⟩,
  ⟨413, 129, 8, 8, 80⟩,
  ⟨413, 132, 8, 8, 80⟩,
  ⟨413, 133, 8, 8, 96⟩,
  ⟨413, 136, 8, 8, 80⟩,
  ⟨413, 137, 6, 8, 96⟩,
  ⟨413, 144, 8, 8, 80⟩,
  ⟨413, 148, 6, 8, 96⟩,
  ⟨413, 256, 8, 8, 48⟩,
  ⟨413, 257, 8, 8, 80⟩,
  ⟨413, 260, 8, 8, 80⟩,
  ⟨413, 261, 8, 8, 96⟩,
  ⟨413, 264, 8, 8, 80⟩,
  ⟨413, 265, 6, 8, 96⟩,
  ⟨413, 272, 8, 8, 80⟩,
  ⟨413, 276, 6, 8, 96⟩,
  ⟨413, 384, 8, 8, 80⟩,
  ⟨413, 385, 6, 8, 96⟩,
  ⟨413, 388, 6, 8, 96⟩,
  ⟨413, 389, 6, 8, 96⟩,
  ⟨413, 392, 6, 8, 90⟩,
  ⟨413, 393, 6, 8, 90⟩,
  ⟨413, 400, 6, 8, 90⟩,
  ⟨413, 404, 6, 8, 90⟩,
  ⟨414, 2, 8, 6, 48⟩,
  ⟨414, 4, 8, 8, 48⟩,
  ⟨414, 8, 8, 8, 48⟩,
  ⟨414, 10, 8, 8, 80⟩,
  ⟨414, 16, 8, 6, 48⟩,
  ⟨414, 18, 8, 8, 80⟩,
  ⟨414, 20, 8, 8, 80⟩,
  ⟨414, 128, 8, 8, 48⟩,
  ⟨414, 130, 8, 8, 80⟩,
  ⟨414, 132, 8, 8, 80⟩,
  ⟨414, 136, 8, 8, 80⟩,
  ⟨414, 138, 6, 8, 96⟩,
  ⟨414, 144, 8, 8, 80⟩,
  ⟨414, 146, 8, 8, 96⟩,
  ⟨414, 148, 6, 8, 96⟩,
  ⟨414, 256, 8, 8, 48⟩,
  ⟨414, 258, 8, 8, 80⟩,
  ⟨414, 260, 8, 8, 80⟩,
  ⟨414, 264, 8, 8, 80⟩,
  ⟨414, 266, 6, 8, 96⟩,
  ⟨414, 272, 8, 8, 80⟩,
  ⟨414, 274, 8, 8, 96⟩,
  ⟨414, 276, 6, 8, 96⟩,
  ⟨414, 384, 8, 8, 80⟩,
  ⟨414, 386, 6, 8, 96⟩,
  ⟨414, 388, 6, 8, 90⟩,
  ⟨414, 392, 6, 8, 90⟩,
  ⟨414, 394, 6, 8, 90⟩,
  ⟨414, 400, 6, 8, 96⟩,
  ⟨414, 402, 6, 8, 96⟩,
  ⟨414, 404, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range413Keys : erdos1011PriceS10A4L5Range413Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range413Domain 413 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range413Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range413Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range413 {R J : Nat}
    (hR : 413 ≤ R ∧ R < 415) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range413Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range413Keys erdos1011PriceS10A4L5Range413Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range413

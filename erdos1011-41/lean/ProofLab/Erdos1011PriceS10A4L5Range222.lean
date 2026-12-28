import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range222Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range222Table : List Erdos1011PriceWitness := [
  ⟨222, 2, 8, 6, 48⟩,
  ⟨222, 4, 8, 8, 48⟩,
  ⟨222, 8, 8, 8, 48⟩,
  ⟨222, 10, 8, 8, 80⟩,
  ⟨222, 16, 8, 6, 48⟩,
  ⟨222, 18, 8, 8, 80⟩,
  ⟨222, 20, 8, 8, 80⟩,
  ⟨222, 64, 8, 8, 48⟩,
  ⟨222, 66, 8, 8, 80⟩,
  ⟨222, 68, 8, 8, 80⟩,
  ⟨222, 72, 8, 8, 80⟩,
  ⟨222, 74, 6, 8, 96⟩,
  ⟨222, 80, 8, 8, 80⟩,
  ⟨222, 82, 8, 8, 96⟩,
  ⟨222, 84, 6, 8, 96⟩,
  ⟨222, 128, 8, 8, 48⟩,
  ⟨222, 130, 8, 8, 80⟩,
  ⟨222, 132, 8, 8, 80⟩,
  ⟨222, 136, 8, 8, 80⟩,
  ⟨222, 138, 6, 8, 96⟩,
  ⟨222, 144, 8, 8, 80⟩,
  ⟨222, 146, 8, 8, 96⟩,
  ⟨222, 148, 6, 8, 96⟩,
  ⟨222, 192, 8, 8, 80⟩,
  ⟨222, 194, 6, 8, 96⟩,
  ⟨222, 196, 6, 8, 90⟩,
  ⟨222, 200, 6, 8, 90⟩,
  ⟨222, 202, 6, 8, 90⟩,
  ⟨222, 208, 6, 8, 96⟩,
  ⟨222, 210, 6, 8, 96⟩,
  ⟨222, 212, 6, 8, 90⟩,
  ⟨223, 1, 6, 6, 56⟩,
  ⟨223, 2, 6, 6, 56⟩,
  ⟨223, 4, 6, 6, 56⟩,
  ⟨223, 5, 6, 8, 86⟩,
  ⟨223, 8, 6, 6, 56⟩,
  ⟨223, 9, 6, 8, 86⟩,
  ⟨223, 10, 6, 8, 86⟩,
  ⟨223, 16, 6, 6, 56⟩,
  ⟨223, 18, 6, 8, 86⟩,
  ⟨223, 20, 6, 8, 86⟩,
  ⟨223, 64, 6, 6, 56⟩,
  ⟨223, 65, 6, 8, 86⟩,
  ⟨223, 66, 6, 8, 86⟩,
  ⟨223, 68, 6, 8, 86⟩,
  ⟨223, 69, 6, 8, 104⟩,
  ⟨223, 72, 6, 8, 86⟩,
  ⟨223, 73, 6, 8, 104⟩,
  ⟨223, 74, 6, 8, 104⟩,
  ⟨223, 80, 6, 8, 86⟩,
  ⟨223, 82, 6, 8, 104⟩,
  ⟨223, 84, 6, 8, 104⟩,
  ⟨223, 128, 6, 6, 56⟩,
  ⟨223, 129, 6, 8, 86⟩,
  ⟨223, 130, 6, 8, 86⟩,
  ⟨223, 132, 6, 8, 86⟩,
  ⟨223, 133, 6, 8, 104⟩,
  ⟨223, 136, 6, 8, 86⟩,
  ⟨223, 137, 6, 8, 104⟩,
  ⟨223, 138, 6, 8, 104⟩,
  ⟨223, 144, 6, 8, 86⟩,
  ⟨223, 146, 6, 8, 104⟩,
  ⟨223, 148, 6, 8, 104⟩,
  ⟨223, 192, 6, 8, 86⟩,
  ⟨223, 193, 6, 8, 104⟩,
  ⟨223, 194, 6, 8, 104⟩,
  ⟨223, 196, 6, 8, 104⟩,
  ⟨223, 197, 4, 8, 110⟩,
  ⟨223, 200, 6, 8, 104⟩,
  ⟨223, 201, 4, 8, 110⟩,
  ⟨223, 202, 4, 8, 110⟩,
  ⟨223, 208, 6, 8, 104⟩,
  ⟨223, 210, 4, 8, 110⟩,
  ⟨223, 212, 4, 8, 110⟩]

theorem erdos1011PriceS10A4L5Range222Keys : erdos1011PriceS10A4L5Range222Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range222Domain 222 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range222Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range222Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range222 {R J : Nat}
    (hR : 222 ≤ R ∧ R < 224) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range222Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range222Keys erdos1011PriceS10A4L5Range222Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range222

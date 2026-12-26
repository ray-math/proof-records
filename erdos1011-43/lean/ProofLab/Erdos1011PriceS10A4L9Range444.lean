import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range444Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range444Table : List Erdos1011PriceWitness := [
  ⟨444, 4, 6, 6, 48⟩,
  ⟨444, 8, 6, 8, 46⟩,
  ⟨444, 16, 6, 8, 46⟩,
  ⟨444, 20, 6, 8, 70⟩,
  ⟨444, 32, 8, 6, 46⟩,
  ⟨444, 36, 6, 6, 74⟩,
  ⟨444, 40, 6, 8, 72⟩,
  ⟨444, 128, 8, 6, 46⟩,
  ⟨444, 132, 6, 6, 74⟩,
  ⟨444, 136, 6, 8, 72⟩,
  ⟨444, 144, 6, 8, 72⟩,
  ⟨444, 148, 6, 8, 84⟩,
  ⟨444, 160, 6, 6, 76⟩,
  ⟨444, 164, 6, 8, 88⟩,
  ⟨444, 168, 6, 8, 86⟩,
  ⟨444, 256, 6, 6, 48⟩,
  ⟨444, 260, 6, 8, 72⟩,
  ⟨444, 264, 6, 8, 70⟩,
  ⟨444, 272, 6, 8, 70⟩,
  ⟨444, 276, 6, 8, 82⟩,
  ⟨444, 288, 6, 6, 74⟩,
  ⟨444, 292, 6, 8, 86⟩,
  ⟨444, 296, 6, 8, 84⟩,
  ⟨445, 1, 6, 4, 48⟩,
  ⟨445, 4, 6, 4, 48⟩,
  ⟨445, 5, 6, 6, 80⟩,
  ⟨445, 8, 6, 6, 48⟩,
  ⟨445, 9, 6, 6, 80⟩,
  ⟨445, 16, 6, 6, 48⟩,
  ⟨445, 17, 6, 6, 80⟩,
  ⟨445, 20, 6, 6, 80⟩,
  ⟨445, 21, 4, 8, 96⟩,
  ⟨445, 32, 6, 4, 48⟩,
  ⟨445, 33, 6, 6, 78⟩,
  ⟨445, 36, 6, 6, 78⟩,
  ⟨445, 37, 6, 6, 100⟩,
  ⟨445, 40, 6, 6, 80⟩,
  ⟨445, 41, 4, 8, 96⟩,
  ⟨445, 128, 6, 4, 48⟩,
  ⟨445, 129, 6, 6, 78⟩,
  ⟨445, 132, 6, 6, 78⟩,
  ⟨445, 133, 6, 6, 100⟩,
  ⟨445, 136, 6, 6, 80⟩,
  ⟨445, 137, 4, 8, 96⟩,
  ⟨445, 144, 6, 6, 80⟩,
  ⟨445, 145, 4, 8, 96⟩,
  ⟨445, 148, 4, 8, 96⟩,
  ⟨445, 149, 4, 8, 102⟩,
  ⟨445, 160, 6, 6, 80⟩,
  ⟨445, 161, 6, 6, 100⟩,
  ⟨445, 164, 6, 6, 100⟩,
  ⟨445, 165, 4, 8, 110⟩,
  ⟨445, 168, 4, 8, 96⟩,
  ⟨445, 169, 4, 8, 102⟩,
  ⟨445, 256, 6, 6, 48⟩,
  ⟨445, 260, 6, 6, 80⟩,
  ⟨445, 264, 4, 8, 74⟩,
  ⟨445, 272, 4, 8, 74⟩,
  ⟨445, 276, 4, 8, 88⟩,
  ⟨445, 288, 6, 6, 80⟩,
  ⟨445, 292, 4, 8, 96⟩,
  ⟨445, 296, 4, 8, 88⟩]

theorem erdos1011PriceS10A4L9Range444Keys : erdos1011PriceS10A4L9Range444Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range444Domain 444 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range444Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range444Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range444 {R J : Nat}
    (hR : 444 ≤ R ∧ R < 446) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range444Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range444Keys erdos1011PriceS10A4L9Range444Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range444

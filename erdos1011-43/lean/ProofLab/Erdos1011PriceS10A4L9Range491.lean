import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range491Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range491Table : List Erdos1011PriceWitness := [
  ⟨491, 1, 6, 6, 50⟩,
  ⟨491, 2, 6, 4, 50⟩,
  ⟨491, 8, 6, 2, 48⟩,
  ⟨491, 9, 6, 6, 80⟩,
  ⟨491, 10, 6, 4, 80⟩,
  ⟨491, 32, 6, 4, 50⟩,
  ⟨491, 33, 6, 6, 82⟩,
  ⟨491, 34, 6, 6, 80⟩,
  ⟨491, 40, 6, 4, 80⟩,
  ⟨491, 41, 6, 6, 102⟩,
  ⟨491, 42, 6, 6, 100⟩,
  ⟨491, 64, 6, 6, 50⟩,
  ⟨491, 65, 4, 8, 80⟩,
  ⟨491, 66, 6, 6, 82⟩,
  ⟨491, 72, 6, 6, 80⟩,
  ⟨491, 73, 4, 8, 96⟩,
  ⟨491, 74, 6, 6, 102⟩,
  ⟨491, 128, 6, 6, 50⟩,
  ⟨491, 129, 4, 8, 80⟩,
  ⟨491, 130, 6, 6, 82⟩,
  ⟨491, 136, 6, 6, 80⟩,
  ⟨491, 137, 4, 8, 96⟩,
  ⟨491, 138, 6, 6, 102⟩,
  ⟨491, 160, 6, 6, 82⟩,
  ⟨491, 161, 4, 8, 94⟩,
  ⟨491, 162, 4, 8, 102⟩,
  ⟨491, 168, 6, 6, 102⟩,
  ⟨491, 169, 4, 8, 102⟩,
  ⟨491, 170, 4, 8, 110⟩,
  ⟨491, 256, 6, 6, 50⟩,
  ⟨491, 258, 6, 6, 82⟩,
  ⟨491, 264, 6, 6, 80⟩,
  ⟨491, 266, 6, 6, 102⟩,
  ⟨491, 288, 6, 6, 82⟩,
  ⟨491, 290, 4, 8, 102⟩,
  ⟨491, 296, 6, 6, 102⟩,
  ⟨491, 298, 4, 8, 110⟩,
  ⟨491, 320, 4, 8, 80⟩,
  ⟨491, 322, 4, 8, 94⟩,
  ⟨491, 328, 4, 8, 96⟩,
  ⟨491, 330, 4, 8, 102⟩,
  ⟨492, 4, 6, 6, 48⟩,
  ⟨492, 8, 8, 6, 46⟩,
  ⟨492, 32, 8, 6, 46⟩,
  ⟨492, 36, 6, 6, 74⟩,
  ⟨492, 40, 6, 6, 76⟩,
  ⟨492, 64, 6, 8, 46⟩,
  ⟨492, 68, 6, 8, 70⟩,
  ⟨492, 72, 6, 8, 72⟩,
  ⟨492, 128, 6, 8, 46⟩,
  ⟨492, 132, 6, 8, 70⟩,
  ⟨492, 136, 6, 8, 72⟩,
  ⟨492, 160, 6, 8, 72⟩,
  ⟨492, 164, 6, 8, 84⟩,
  ⟨492, 168, 6, 8, 86⟩,
  ⟨492, 256, 6, 6, 48⟩,
  ⟨492, 260, 6, 8, 72⟩,
  ⟨492, 264, 6, 6, 74⟩,
  ⟨492, 288, 6, 6, 74⟩,
  ⟨492, 292, 6, 8, 86⟩,
  ⟨492, 296, 6, 8, 88⟩,
  ⟨492, 320, 6, 8, 70⟩,
  ⟨492, 324, 6, 8, 82⟩,
  ⟨492, 328, 6, 8, 84⟩]

theorem erdos1011PriceS10A4L9Range491Keys : erdos1011PriceS10A4L9Range491Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range491Domain 491 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range491Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range491Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range491 {R J : Nat}
    (hR : 491 ≤ R ∧ R < 493) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range491Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range491Keys erdos1011PriceS10A4L9Range491Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range491

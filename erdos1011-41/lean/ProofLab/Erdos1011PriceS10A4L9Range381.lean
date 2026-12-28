import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range381Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range381Table : List Erdos1011PriceWitness := [
  ⟨381, 1, 6, 4, 48⟩,
  ⟨381, 4, 6, 4, 48⟩,
  ⟨381, 5, 6, 6, 80⟩,
  ⟨381, 8, 6, 6, 48⟩,
  ⟨381, 9, 6, 6, 80⟩,
  ⟨381, 16, 6, 6, 48⟩,
  ⟨381, 17, 6, 6, 80⟩,
  ⟨381, 20, 6, 6, 80⟩,
  ⟨381, 21, 4, 8, 96⟩,
  ⟨381, 32, 6, 6, 48⟩,
  ⟨381, 33, 6, 6, 80⟩,
  ⟨381, 36, 6, 6, 80⟩,
  ⟨381, 37, 4, 8, 96⟩,
  ⟨381, 40, 4, 8, 74⟩,
  ⟨381, 41, 4, 8, 88⟩,
  ⟨381, 64, 6, 4, 48⟩,
  ⟨381, 65, 6, 6, 78⟩,
  ⟨381, 68, 6, 6, 78⟩,
  ⟨381, 69, 6, 6, 100⟩,
  ⟨381, 72, 6, 6, 80⟩,
  ⟨381, 73, 4, 8, 96⟩,
  ⟨381, 80, 6, 6, 80⟩,
  ⟨381, 81, 4, 8, 96⟩,
  ⟨381, 84, 4, 8, 96⟩,
  ⟨381, 85, 4, 8, 102⟩,
  ⟨381, 256, 6, 4, 48⟩,
  ⟨381, 260, 6, 6, 78⟩,
  ⟨381, 264, 6, 6, 80⟩,
  ⟨381, 272, 6, 6, 80⟩,
  ⟨381, 276, 4, 8, 96⟩,
  ⟨381, 288, 6, 6, 80⟩,
  ⟨381, 292, 4, 8, 96⟩,
  ⟨381, 296, 4, 8, 88⟩,
  ⟨381, 320, 6, 6, 80⟩,
  ⟨381, 324, 6, 6, 100⟩,
  ⟨381, 328, 4, 8, 96⟩,
  ⟨381, 336, 4, 8, 96⟩,
  ⟨381, 340, 4, 8, 102⟩,
  ⟨382, 2, 6, 4, 50⟩,
  ⟨382, 4, 6, 6, 50⟩,
  ⟨382, 8, 6, 6, 50⟩,
  ⟨382, 10, 6, 6, 82⟩,
  ⟨382, 16, 6, 6, 50⟩,
  ⟨382, 18, 6, 6, 82⟩,
  ⟨382, 20, 4, 8, 80⟩,
  ⟨382, 32, 6, 6, 50⟩,
  ⟨382, 34, 6, 6, 82⟩,
  ⟨382, 36, 4, 8, 80⟩,
  ⟨382, 40, 4, 8, 80⟩,
  ⟨382, 42, 4, 8, 94⟩,
  ⟨382, 64, 6, 4, 50⟩,
  ⟨382, 66, 6, 6, 80⟩,
  ⟨382, 68, 6, 6, 82⟩,
  ⟨382, 72, 6, 6, 82⟩,
  ⟨382, 74, 4, 8, 102⟩,
  ⟨382, 80, 6, 6, 82⟩,
  ⟨382, 82, 4, 8, 102⟩,
  ⟨382, 84, 4, 8, 94⟩,
  ⟨382, 256, 6, 2, 48⟩,
  ⟨382, 258, 6, 4, 80⟩,
  ⟨382, 260, 6, 6, 80⟩,
  ⟨382, 264, 6, 6, 80⟩,
  ⟨382, 266, 6, 6, 102⟩,
  ⟨382, 272, 6, 6, 80⟩,
  ⟨382, 274, 6, 6, 102⟩,
  ⟨382, 276, 4, 8, 96⟩,
  ⟨382, 288, 6, 6, 80⟩,
  ⟨382, 290, 6, 6, 102⟩,
  ⟨382, 292, 4, 8, 96⟩,
  ⟨382, 296, 4, 8, 96⟩,
  ⟨382, 298, 4, 8, 102⟩,
  ⟨382, 320, 6, 4, 80⟩,
  ⟨382, 322, 6, 6, 100⟩,
  ⟨382, 324, 6, 6, 102⟩,
  ⟨382, 328, 6, 6, 102⟩,
  ⟨382, 330, 4, 8, 110⟩,
  ⟨382, 336, 6, 6, 102⟩,
  ⟨382, 338, 4, 8, 110⟩,
  ⟨382, 340, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L9Range381Keys : erdos1011PriceS10A4L9Range381Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range381Domain 381 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range381Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range381Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range381 {R J : Nat}
    (hR : 381 ≤ R ∧ R < 383) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range381Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range381Keys erdos1011PriceS10A4L9Range381Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range381

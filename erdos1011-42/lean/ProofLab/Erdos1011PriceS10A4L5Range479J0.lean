import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range479J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 456))
def erdos1011PriceS10A4L5Range479J0Table : List Erdos1011PriceWitness := [
  ⟨479, 1, 4, 4, 48⟩,
  ⟨479, 2, 4, 4, 48⟩,
  ⟨479, 4, 4, 4, 48⟩,
  ⟨479, 5, 4, 6, 74⟩,
  ⟨479, 8, 4, 4, 48⟩,
  ⟨479, 9, 4, 6, 74⟩,
  ⟨479, 10, 4, 6, 74⟩,
  ⟨479, 16, 4, 4, 48⟩,
  ⟨479, 18, 4, 6, 74⟩,
  ⟨479, 20, 4, 6, 74⟩,
  ⟨479, 64, 4, 4, 48⟩,
  ⟨479, 65, 4, 6, 74⟩,
  ⟨479, 66, 4, 6, 74⟩,
  ⟨479, 68, 4, 6, 74⟩,
  ⟨479, 69, 4, 8, 94⟩,
  ⟨479, 72, 4, 6, 74⟩,
  ⟨479, 73, 4, 8, 94⟩,
  ⟨479, 74, 4, 8, 94⟩,
  ⟨479, 80, 4, 6, 74⟩,
  ⟨479, 82, 4, 8, 94⟩,
  ⟨479, 84, 4, 8, 94⟩,
  ⟨479, 128, 4, 4, 48⟩,
  ⟨479, 129, 4, 6, 74⟩,
  ⟨479, 130, 4, 6, 74⟩,
  ⟨479, 132, 4, 6, 74⟩,
  ⟨479, 133, 4, 8, 94⟩,
  ⟨479, 136, 4, 6, 74⟩,
  ⟨479, 137, 4, 8, 94⟩,
  ⟨479, 138, 4, 8, 94⟩,
  ⟨479, 144, 4, 6, 74⟩,
  ⟨479, 146, 4, 8, 94⟩,
  ⟨479, 148, 4, 8, 94⟩,
  ⟨479, 192, 4, 6, 74⟩,
  ⟨479, 193, 4, 8, 94⟩,
  ⟨479, 194, 4, 8, 94⟩,
  ⟨479, 196, 4, 8, 94⟩,
  ⟨479, 197, 4, 8, 104⟩,
  ⟨479, 200, 4, 8, 94⟩,
  ⟨479, 201, 4, 8, 104⟩,
  ⟨479, 202, 4, 8, 104⟩,
  ⟨479, 208, 4, 8, 94⟩,
  ⟨479, 210, 4, 8, 104⟩,
  ⟨479, 212, 4, 8, 104⟩,
  ⟨479, 256, 4, 4, 48⟩,
  ⟨479, 257, 4, 6, 74⟩,
  ⟨479, 258, 4, 6, 74⟩,
  ⟨479, 260, 4, 6, 74⟩,
  ⟨479, 261, 4, 8, 94⟩,
  ⟨479, 264, 4, 6, 74⟩,
  ⟨479, 265, 4, 8, 94⟩,
  ⟨479, 266, 4, 8, 94⟩,
  ⟨479, 272, 4, 6, 74⟩,
  ⟨479, 274, 4, 8, 94⟩,
  ⟨479, 276, 4, 8, 94⟩,
  ⟨479, 320, 4, 6, 74⟩,
  ⟨479, 321, 4, 8, 94⟩,
  ⟨479, 322, 4, 8, 94⟩,
  ⟨479, 324, 4, 8, 94⟩,
  ⟨479, 325, 4, 8, 104⟩,
  ⟨479, 328, 4, 8, 94⟩,
  ⟨479, 329, 4, 8, 104⟩,
  ⟨479, 330, 4, 8, 104⟩,
  ⟨479, 336, 4, 8, 94⟩,
  ⟨479, 338, 4, 8, 104⟩,
  ⟨479, 340, 4, 8, 104⟩,
  ⟨479, 384, 4, 6, 74⟩,
  ⟨479, 385, 4, 8, 94⟩,
  ⟨479, 386, 4, 8, 94⟩,
  ⟨479, 388, 4, 8, 94⟩,
  ⟨479, 389, 4, 8, 104⟩,
  ⟨479, 392, 4, 8, 94⟩,
  ⟨479, 393, 4, 8, 104⟩,
  ⟨479, 394, 4, 8, 104⟩,
  ⟨479, 400, 4, 8, 94⟩,
  ⟨479, 402, 4, 8, 104⟩,
  ⟨479, 404, 4, 8, 104⟩,
  ⟨479, 448, 4, 8, 94⟩,
  ⟨479, 449, 4, 8, 104⟩,
  ⟨479, 450, 4, 8, 104⟩,
  ⟨479, 452, 4, 8, 104⟩]

theorem erdos1011PriceS10A4L5Range479J0Keys : erdos1011PriceS10A4L5Range479J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range479J0Domain 479 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range479J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range479J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range479J0 {R J : Nat}
    (hR : 479 ≤ R ∧ R < 480) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 456)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range479J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range479J0Keys erdos1011PriceS10A4L5Range479J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range479J0

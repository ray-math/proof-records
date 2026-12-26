import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range506J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 464))
def erdos1011PriceS10A4L5Range506J0Table : List Erdos1011PriceWitness := [
  ⟨506, 2, 6, 2, 48⟩,
  ⟨506, 8, 6, 4, 50⟩,
  ⟨506, 10, 6, 4, 80⟩,
  ⟨506, 16, 6, 4, 50⟩,
  ⟨506, 18, 6, 4, 80⟩,
  ⟨506, 32, 6, 6, 50⟩,
  ⟨506, 34, 6, 6, 80⟩,
  ⟨506, 40, 6, 6, 82⟩,
  ⟨506, 42, 6, 6, 102⟩,
  ⟨506, 48, 6, 6, 82⟩,
  ⟨506, 50, 6, 6, 102⟩,
  ⟨506, 64, 6, 6, 50⟩,
  ⟨506, 66, 6, 6, 80⟩,
  ⟨506, 72, 6, 6, 82⟩,
  ⟨506, 74, 6, 6, 102⟩,
  ⟨506, 80, 6, 6, 82⟩,
  ⟨506, 82, 6, 6, 102⟩,
  ⟨506, 96, 4, 8, 80⟩,
  ⟨506, 98, 4, 8, 96⟩,
  ⟨506, 104, 4, 8, 94⟩,
  ⟨506, 106, 4, 8, 102⟩,
  ⟨506, 112, 4, 8, 94⟩,
  ⟨506, 114, 4, 8, 102⟩,
  ⟨506, 128, 6, 6, 50⟩,
  ⟨506, 130, 6, 6, 80⟩,
  ⟨506, 136, 6, 6, 82⟩,
  ⟨506, 138, 6, 6, 102⟩,
  ⟨506, 144, 6, 6, 82⟩,
  ⟨506, 146, 6, 6, 102⟩,
  ⟨506, 160, 4, 8, 80⟩,
  ⟨506, 162, 4, 8, 96⟩,
  ⟨506, 168, 4, 8, 94⟩,
  ⟨506, 170, 4, 8, 102⟩,
  ⟨506, 176, 4, 8, 94⟩,
  ⟨506, 178, 4, 8, 102⟩,
  ⟨506, 192, 4, 8, 80⟩,
  ⟨506, 194, 4, 8, 96⟩,
  ⟨506, 200, 4, 8, 94⟩,
  ⟨506, 202, 4, 8, 102⟩,
  ⟨506, 208, 4, 8, 94⟩,
  ⟨506, 210, 4, 8, 102⟩,
  ⟨506, 224, 4, 8, 86⟩,
  ⟨506, 226, 4, 8, 94⟩,
  ⟨506, 232, 4, 8, 92⟩,
  ⟨506, 240, 4, 8, 92⟩,
  ⟨506, 256, 6, 6, 50⟩,
  ⟨506, 258, 6, 6, 80⟩,
  ⟨506, 264, 6, 6, 82⟩,
  ⟨506, 266, 6, 6, 102⟩,
  ⟨506, 272, 6, 6, 82⟩,
  ⟨506, 274, 6, 6, 102⟩,
  ⟨506, 288, 4, 8, 80⟩,
  ⟨506, 290, 4, 8, 96⟩,
  ⟨506, 296, 4, 8, 94⟩,
  ⟨506, 298, 4, 8, 102⟩,
  ⟨506, 304, 4, 8, 94⟩,
  ⟨506, 306, 4, 8, 102⟩,
  ⟨506, 320, 4, 8, 80⟩,
  ⟨506, 322, 4, 8, 96⟩,
  ⟨506, 328, 4, 8, 94⟩,
  ⟨506, 330, 4, 8, 102⟩,
  ⟨506, 336, 4, 8, 94⟩,
  ⟨506, 338, 4, 8, 102⟩,
  ⟨506, 352, 4, 8, 86⟩,
  ⟨506, 354, 4, 8, 94⟩,
  ⟨506, 360, 4, 8, 92⟩,
  ⟨506, 368, 4, 8, 92⟩,
  ⟨506, 384, 4, 8, 80⟩,
  ⟨506, 386, 4, 8, 96⟩,
  ⟨506, 392, 4, 8, 94⟩,
  ⟨506, 394, 4, 8, 102⟩,
  ⟨506, 400, 4, 8, 94⟩,
  ⟨506, 402, 4, 8, 102⟩,
  ⟨506, 416, 4, 8, 86⟩,
  ⟨506, 418, 4, 8, 94⟩,
  ⟨506, 424, 4, 8, 92⟩,
  ⟨506, 432, 4, 8, 92⟩,
  ⟨506, 448, 4, 8, 86⟩,
  ⟨506, 450, 4, 8, 94⟩,
  ⟨506, 456, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range506J0Keys : erdos1011PriceS10A4L5Range506J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range506J0Domain 506 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range506J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range506J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range506J0 {R J : Nat}
    (hR : 506 ≤ R ∧ R < 507) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 464)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range506J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range506J0Keys erdos1011PriceS10A4L5Range506J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range506J0

import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range506Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range506Table : List Erdos1011PriceWitness := [
  ⟨506, 2, 6, 2, 48⟩,
  ⟨506, 8, 6, 4, 50⟩,
  ⟨506, 10, 6, 4, 80⟩,
  ⟨506, 16, 6, 6, 50⟩,
  ⟨506, 18, 6, 6, 80⟩,
  ⟨506, 32, 6, 6, 50⟩,
  ⟨506, 34, 6, 6, 80⟩,
  ⟨506, 40, 6, 6, 82⟩,
  ⟨506, 42, 6, 6, 102⟩,
  ⟨506, 64, 6, 4, 50⟩,
  ⟨506, 66, 6, 4, 80⟩,
  ⟨506, 72, 6, 6, 80⟩,
  ⟨506, 74, 6, 6, 100⟩,
  ⟨506, 80, 6, 6, 82⟩,
  ⟨506, 82, 6, 6, 102⟩,
  ⟨506, 128, 6, 6, 50⟩,
  ⟨506, 130, 6, 6, 80⟩,
  ⟨506, 136, 6, 6, 82⟩,
  ⟨506, 138, 6, 6, 102⟩,
  ⟨506, 144, 4, 8, 80⟩,
  ⟨506, 146, 4, 8, 96⟩,
  ⟨506, 160, 4, 8, 80⟩,
  ⟨506, 162, 4, 8, 96⟩,
  ⟨506, 168, 4, 8, 94⟩,
  ⟨506, 170, 4, 8, 102⟩,
  ⟨506, 192, 6, 6, 82⟩,
  ⟨506, 194, 6, 6, 102⟩,
  ⟨506, 200, 4, 8, 102⟩,
  ⟨506, 202, 4, 8, 110⟩,
  ⟨506, 208, 4, 8, 94⟩,
  ⟨506, 210, 4, 8, 102⟩,
  ⟨506, 256, 6, 6, 50⟩,
  ⟨506, 258, 6, 6, 80⟩,
  ⟨506, 264, 6, 6, 82⟩,
  ⟨506, 266, 6, 6, 102⟩,
  ⟨506, 272, 4, 8, 80⟩,
  ⟨506, 274, 4, 8, 96⟩,
  ⟨506, 288, 4, 8, 80⟩,
  ⟨506, 290, 4, 8, 96⟩,
  ⟨506, 296, 4, 8, 94⟩,
  ⟨506, 298, 4, 8, 102⟩,
  ⟨506, 320, 6, 6, 82⟩,
  ⟨506, 322, 6, 6, 102⟩,
  ⟨506, 328, 4, 8, 102⟩,
  ⟨506, 330, 4, 8, 110⟩,
  ⟨506, 336, 4, 8, 94⟩,
  ⟨506, 338, 4, 8, 102⟩,
  ⟨506, 384, 4, 8, 80⟩,
  ⟨506, 386, 4, 8, 96⟩,
  ⟨506, 392, 4, 8, 94⟩,
  ⟨506, 394, 4, 8, 102⟩,
  ⟨506, 400, 4, 8, 86⟩,
  ⟨506, 402, 4, 8, 94⟩,
  ⟨506, 416, 4, 8, 86⟩,
  ⟨506, 418, 4, 8, 94⟩,
  ⟨506, 424, 4, 8, 92⟩,
  ⟨506, 448, 4, 8, 94⟩,
  ⟨506, 450, 4, 8, 102⟩,
  ⟨506, 456, 4, 8, 100⟩,
  ⟨506, 464, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L7Range506Keys : erdos1011PriceS10A4L7Range506Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range506Domain 506 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range506Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range506Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range506 {R J : Nat}
    (hR : 506 ≤ R ∧ R < 507) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range506Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range506Keys erdos1011PriceS10A4L7Range506Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range506

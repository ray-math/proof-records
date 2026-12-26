import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range472Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range472Table : List Erdos1011PriceWitness := [
  ⟨472, 8, 8, 8, 40⟩,
  ⟨472, 16, 8, 6, 40⟩,
  ⟨472, 64, 8, 6, 38⟩,
  ⟨472, 72, 8, 8, 64⟩,
  ⟨472, 80, 8, 8, 64⟩,
  ⟨472, 128, 8, 8, 40⟩,
  ⟨472, 136, 6, 8, 64⟩,
  ⟨472, 144, 8, 8, 64⟩,
  ⟨472, 192, 8, 8, 64⟩,
  ⟨472, 200, 6, 8, 72⟩,
  ⟨472, 208, 8, 8, 72⟩,
  ⟨472, 256, 8, 8, 40⟩,
  ⟨472, 264, 6, 8, 64⟩,
  ⟨472, 272, 8, 8, 64⟩,
  ⟨472, 320, 8, 8, 64⟩,
  ⟨472, 328, 6, 8, 72⟩,
  ⟨472, 336, 8, 8, 72⟩,
  ⟨472, 384, 6, 8, 58⟩,
  ⟨472, 392, 6, 8, 62⟩,
  ⟨472, 400, 6, 8, 64⟩,
  ⟨472, 448, 6, 8, 66⟩,
  ⟨472, 456, 6, 8, 58⟩,
  ⟨472, 464, 6, 8, 60⟩,
  ⟨473, 1, 6, 6, 48⟩,
  ⟨473, 8, 6, 6, 48⟩,
  ⟨473, 9, 6, 8, 72⟩,
  ⟨473, 16, 8, 6, 46⟩,
  ⟨473, 17, 6, 6, 74⟩,
  ⟨473, 64, 8, 6, 46⟩,
  ⟨473, 72, 6, 6, 74⟩,
  ⟨473, 80, 6, 6, 76⟩,
  ⟨473, 128, 6, 8, 46⟩,
  ⟨473, 129, 6, 8, 70⟩,
  ⟨473, 136, 6, 8, 70⟩,
  ⟨473, 137, 6, 8, 82⟩,
  ⟨473, 144, 6, 8, 72⟩,
  ⟨473, 145, 6, 8, 84⟩,
  ⟨473, 192, 6, 8, 72⟩,
  ⟨473, 200, 6, 8, 84⟩,
  ⟨473, 208, 6, 8, 86⟩,
  ⟨473, 256, 6, 8, 46⟩,
  ⟨473, 257, 6, 8, 70⟩,
  ⟨473, 264, 6, 8, 70⟩,
  ⟨473, 265, 6, 8, 82⟩,
  ⟨473, 272, 6, 8, 72⟩,
  ⟨473, 273, 6, 8, 84⟩,
  ⟨473, 320, 6, 8, 72⟩,
  ⟨473, 328, 6, 8, 84⟩,
  ⟨473, 336, 6, 8, 86⟩,
  ⟨473, 384, 6, 8, 68⟩,
  ⟨473, 385, 4, 8, 78⟩,
  ⟨473, 392, 4, 8, 78⟩,
  ⟨473, 393, 4, 8, 72⟩,
  ⟨473, 400, 6, 8, 82⟩,
  ⟨473, 401, 4, 8, 78⟩,
  ⟨473, 448, 6, 8, 82⟩,
  ⟨473, 456, 4, 8, 78⟩,
  ⟨473, 464, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range472Keys : erdos1011PriceS10A4L7Range472Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range472Domain 472 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range472Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range472Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range472 {R J : Nat}
    (hR : 472 ≤ R ∧ R < 474) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range472Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range472Keys erdos1011PriceS10A4L7Range472Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range472

import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range498Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range498Table : List Erdos1011PriceWitness := [
  ⟨498, 2, 8, 4, 46⟩,
  ⟨498, 16, 8, 6, 48⟩,
  ⟨498, 18, 6, 6, 74⟩,
  ⟨498, 32, 6, 8, 48⟩,
  ⟨498, 34, 6, 8, 74⟩,
  ⟨498, 64, 8, 6, 46⟩,
  ⟨498, 66, 6, 6, 76⟩,
  ⟨498, 80, 6, 6, 76⟩,
  ⟨498, 82, 6, 8, 90⟩,
  ⟨498, 128, 6, 8, 48⟩,
  ⟨498, 130, 6, 8, 74⟩,
  ⟨498, 144, 6, 8, 72⟩,
  ⟨498, 146, 6, 8, 86⟩,
  ⟨498, 160, 6, 8, 70⟩,
  ⟨498, 162, 6, 8, 84⟩,
  ⟨498, 192, 6, 8, 74⟩,
  ⟨498, 194, 6, 8, 88⟩,
  ⟨498, 208, 6, 8, 86⟩,
  ⟨498, 210, 6, 8, 88⟩,
  ⟨498, 256, 6, 8, 48⟩,
  ⟨498, 258, 6, 8, 74⟩,
  ⟨498, 272, 6, 8, 72⟩,
  ⟨498, 274, 6, 8, 86⟩,
  ⟨498, 288, 6, 8, 70⟩,
  ⟨498, 290, 6, 8, 84⟩,
  ⟨498, 320, 6, 8, 74⟩,
  ⟨498, 322, 6, 8, 88⟩,
  ⟨498, 336, 6, 8, 86⟩,
  ⟨498, 338, 6, 8, 88⟩,
  ⟨498, 384, 6, 8, 70⟩,
  ⟨498, 386, 6, 8, 84⟩,
  ⟨498, 400, 6, 8, 82⟩,
  ⟨498, 402, 6, 8, 84⟩,
  ⟨498, 416, 4, 8, 76⟩,
  ⟨498, 418, 4, 8, 78⟩,
  ⟨498, 448, 6, 8, 84⟩,
  ⟨498, 450, 6, 8, 86⟩,
  ⟨498, 464, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range498Keys : erdos1011PriceS10A4L7Range498Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range498Domain 498 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range498Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range498Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range498 {R J : Nat}
    (hR : 498 ≤ R ∧ R < 499) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range498Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range498Keys erdos1011PriceS10A4L7Range498Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range498

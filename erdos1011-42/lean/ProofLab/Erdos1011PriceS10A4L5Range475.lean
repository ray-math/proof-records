import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range475Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range475Table : List Erdos1011PriceWitness := [
  ⟨475, 1, 6, 6, 52⟩,
  ⟨475, 2, 6, 4, 52⟩,
  ⟨475, 8, 6, 4, 52⟩,
  ⟨475, 9, 6, 6, 84⟩,
  ⟨475, 10, 6, 6, 84⟩,
  ⟨475, 16, 6, 6, 52⟩,
  ⟨475, 18, 6, 6, 84⟩,
  ⟨475, 64, 6, 6, 52⟩,
  ⟨475, 65, 6, 8, 82⟩,
  ⟨475, 66, 6, 6, 84⟩,
  ⟨475, 72, 6, 6, 84⟩,
  ⟨475, 73, 6, 8, 102⟩,
  ⟨475, 74, 6, 8, 104⟩,
  ⟨475, 80, 6, 8, 82⟩,
  ⟨475, 82, 6, 8, 102⟩,
  ⟨475, 128, 6, 6, 52⟩,
  ⟨475, 129, 6, 8, 82⟩,
  ⟨475, 130, 6, 6, 84⟩,
  ⟨475, 136, 6, 6, 84⟩,
  ⟨475, 137, 6, 8, 102⟩,
  ⟨475, 138, 6, 8, 104⟩,
  ⟨475, 144, 6, 8, 82⟩,
  ⟨475, 146, 6, 8, 102⟩,
  ⟨475, 192, 6, 8, 82⟩,
  ⟨475, 193, 4, 8, 96⟩,
  ⟨475, 194, 6, 8, 102⟩,
  ⟨475, 200, 6, 8, 102⟩,
  ⟨475, 201, 4, 8, 102⟩,
  ⟨475, 202, 4, 8, 110⟩,
  ⟨475, 208, 4, 8, 96⟩,
  ⟨475, 210, 4, 8, 102⟩,
  ⟨475, 256, 6, 6, 52⟩,
  ⟨475, 257, 6, 8, 82⟩,
  ⟨475, 258, 6, 6, 84⟩,
  ⟨475, 264, 6, 6, 84⟩,
  ⟨475, 265, 6, 8, 102⟩,
  ⟨475, 266, 6, 8, 104⟩,
  ⟨475, 272, 6, 8, 82⟩,
  ⟨475, 274, 6, 8, 102⟩,
  ⟨475, 320, 6, 8, 82⟩,
  ⟨475, 321, 4, 8, 96⟩,
  ⟨475, 322, 6, 8, 102⟩,
  ⟨475, 328, 6, 8, 102⟩,
  ⟨475, 329, 4, 8, 102⟩,
  ⟨475, 330, 4, 8, 110⟩,
  ⟨475, 336, 4, 8, 96⟩,
  ⟨475, 338, 4, 8, 102⟩,
  ⟨475, 384, 6, 8, 82⟩,
  ⟨475, 385, 4, 8, 96⟩,
  ⟨475, 386, 6, 8, 102⟩,
  ⟨475, 392, 6, 8, 102⟩,
  ⟨475, 393, 4, 8, 102⟩,
  ⟨475, 394, 4, 8, 110⟩,
  ⟨475, 400, 4, 8, 96⟩,
  ⟨475, 402, 4, 8, 102⟩,
  ⟨475, 448, 4, 8, 96⟩,
  ⟨475, 449, 4, 8, 94⟩,
  ⟨475, 450, 4, 8, 102⟩,
  ⟨475, 456, 4, 8, 102⟩,
  ⟨475, 464, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L5Range475Keys : erdos1011PriceS10A4L5Range475Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range475Domain 475 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range475Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range475Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range475 {R J : Nat}
    (hR : 475 ≤ R ∧ R < 476) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range475Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range475Keys erdos1011PriceS10A4L5Range475Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range475

import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range445Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range445Table : List Erdos1011PriceWitness := [
  ⟨445, 1, 6, 4, 52⟩,
  ⟨445, 4, 6, 4, 52⟩,
  ⟨445, 5, 6, 6, 84⟩,
  ⟨445, 8, 6, 6, 52⟩,
  ⟨445, 9, 6, 6, 84⟩,
  ⟨445, 16, 6, 6, 52⟩,
  ⟨445, 20, 6, 6, 84⟩,
  ⟨445, 32, 6, 6, 52⟩,
  ⟨445, 33, 6, 6, 84⟩,
  ⟨445, 36, 6, 6, 84⟩,
  ⟨445, 37, 6, 8, 104⟩,
  ⟨445, 40, 6, 8, 82⟩,
  ⟨445, 41, 6, 8, 102⟩,
  ⟨445, 48, 6, 8, 82⟩,
  ⟨445, 52, 6, 8, 102⟩,
  ⟨445, 128, 6, 6, 52⟩,
  ⟨445, 129, 6, 6, 84⟩,
  ⟨445, 132, 6, 6, 84⟩,
  ⟨445, 133, 6, 8, 104⟩,
  ⟨445, 136, 6, 8, 82⟩,
  ⟨445, 137, 6, 8, 102⟩,
  ⟨445, 144, 6, 8, 82⟩,
  ⟨445, 148, 6, 8, 102⟩,
  ⟨445, 160, 6, 8, 82⟩,
  ⟨445, 161, 6, 8, 102⟩,
  ⟨445, 164, 6, 8, 102⟩,
  ⟨445, 165, 4, 8, 110⟩,
  ⟨445, 168, 4, 8, 96⟩,
  ⟨445, 169, 4, 8, 102⟩,
  ⟨445, 176, 4, 8, 96⟩,
  ⟨445, 180, 4, 8, 102⟩,
  ⟨445, 256, 6, 6, 52⟩,
  ⟨445, 257, 6, 6, 84⟩,
  ⟨445, 260, 6, 6, 84⟩,
  ⟨445, 261, 6, 8, 104⟩,
  ⟨445, 264, 6, 8, 82⟩,
  ⟨445, 265, 6, 8, 102⟩,
  ⟨445, 272, 6, 8, 82⟩,
  ⟨445, 276, 6, 8, 102⟩,
  ⟨445, 288, 6, 8, 82⟩,
  ⟨445, 289, 6, 8, 102⟩,
  ⟨445, 292, 6, 8, 102⟩,
  ⟨445, 293, 4, 8, 110⟩,
  ⟨445, 296, 4, 8, 96⟩,
  ⟨445, 297, 4, 8, 102⟩,
  ⟨445, 304, 4, 8, 96⟩,
  ⟨445, 308, 4, 8, 102⟩,
  ⟨445, 384, 6, 8, 82⟩,
  ⟨445, 385, 6, 8, 102⟩,
  ⟨445, 388, 6, 8, 102⟩,
  ⟨445, 389, 4, 8, 110⟩,
  ⟨445, 392, 4, 8, 96⟩,
  ⟨445, 393, 4, 8, 102⟩,
  ⟨445, 400, 4, 8, 96⟩,
  ⟨445, 404, 4, 8, 102⟩,
  ⟨445, 416, 4, 8, 96⟩,
  ⟨445, 417, 4, 8, 102⟩,
  ⟨445, 420, 4, 8, 102⟩,
  ⟨445, 424, 4, 8, 94⟩,
  ⟨445, 432, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L5Range445Keys : erdos1011PriceS10A4L5Range445Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range445Domain 445 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range445Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range445Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range445 {R J : Nat}
    (hR : 445 ≤ R ∧ R < 446) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range445Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range445Keys erdos1011PriceS10A4L5Range445Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range445

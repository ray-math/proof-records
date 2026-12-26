import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range463Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range463Table : List Erdos1011PriceWitness := [
  ⟨463, 1, 4, 4, 28⟩,
  ⟨463, 2, 4, 4, 28⟩,
  ⟨463, 4, 4, 4, 28⟩,
  ⟨463, 5, 3, 5, 50⟩,
  ⟨463, 8, 4, 2, 28⟩,
  ⟨463, 9, 3, 5, 50⟩,
  ⟨463, 10, 3, 5, 50⟩,
  ⟨463, 64, 4, 2, 28⟩,
  ⟨463, 66, 3, 5, 50⟩,
  ⟨463, 68, 3, 5, 50⟩,
  ⟨463, 72, 3, 4, 48⟩,
  ⟨463, 74, 3, 5, 62⟩,
  ⟨463, 128, 4, 4, 28⟩,
  ⟨463, 129, 3, 5, 50⟩,
  ⟨463, 130, 3, 5, 50⟩,
  ⟨463, 132, 3, 5, 50⟩,
  ⟨463, 133, 3, 7, 65⟩,
  ⟨463, 136, 3, 5, 50⟩,
  ⟨463, 137, 3, 6, 64⟩,
  ⟨463, 138, 3, 6, 64⟩,
  ⟨463, 192, 3, 5, 50⟩,
  ⟨463, 194, 3, 6, 64⟩,
  ⟨463, 196, 3, 6, 64⟩,
  ⟨463, 200, 3, 5, 62⟩,
  ⟨463, 202, 3, 7, 73⟩,
  ⟨463, 256, 4, 4, 28⟩,
  ⟨463, 257, 3, 5, 50⟩,
  ⟨463, 258, 3, 5, 50⟩,
  ⟨463, 260, 3, 5, 50⟩,
  ⟨463, 261, 3, 7, 65⟩,
  ⟨463, 264, 3, 5, 50⟩,
  ⟨463, 265, 3, 6, 64⟩,
  ⟨463, 266, 3, 6, 64⟩,
  ⟨463, 320, 3, 5, 50⟩,
  ⟨463, 322, 3, 6, 64⟩,
  ⟨463, 324, 3, 6, 64⟩,
  ⟨463, 328, 3, 5, 62⟩,
  ⟨463, 330, 3, 7, 73⟩,
  ⟨463, 384, 3, 5, 50⟩,
  ⟨463, 385, 3, 7, 65⟩,
  ⟨463, 386, 3, 7, 65⟩,
  ⟨463, 388, 3, 7, 65⟩,
  ⟨463, 389, 2, 8, 72⟩,
  ⟨463, 392, 3, 6, 65⟩,
  ⟨463, 393, 2, 8, 72⟩,
  ⟨463, 394, 2, 8, 74⟩,
  ⟨463, 448, 3, 6, 65⟩,
  ⟨463, 450, 2, 8, 74⟩,
  ⟨463, 452, 2, 8, 72⟩,
  ⟨463, 456, 2, 8, 72⟩,
  ⟨463, 458, 2, 8, 78⟩,
  ⟨464, 16, 8, 4, 30⟩,
  ⟨464, 64, 8, 4, 30⟩,
  ⟨464, 80, 8, 6, 44⟩,
  ⟨464, 128, 6, 8, 32⟩,
  ⟨464, 144, 6, 8, 46⟩,
  ⟨464, 192, 6, 8, 46⟩,
  ⟨464, 208, 6, 8, 48⟩,
  ⟨464, 256, 6, 8, 32⟩,
  ⟨464, 272, 6, 8, 46⟩,
  ⟨464, 320, 6, 8, 46⟩,
  ⟨464, 336, 6, 8, 48⟩,
  ⟨464, 384, 4, 10, 40⟩,
  ⟨464, 400, 4, 10, 44⟩,
  ⟨464, 448, 4, 10, 44⟩,
  ⟨464, 464, 0, 10, 40⟩]

theorem erdos1011PriceS9A5L7Range463Keys : erdos1011PriceS9A5L7Range463Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range463Domain 463 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range463Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range463Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range463 {R J : Nat}
    (hR : 463 ≤ R ∧ R < 465) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range463Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range463Keys erdos1011PriceS9A5L7Range463Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range463

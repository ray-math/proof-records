import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range509Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range509Table : List Erdos1011PriceWitness := [
  ⟨509, 1, 3, 1, 29⟩,
  ⟨509, 4, 3, 1, 29⟩,
  ⟨509, 5, 3, 3, 49⟩,
  ⟨509, 8, 3, 3, 30⟩,
  ⟨509, 9, 3, 3, 49⟩,
  ⟨509, 16, 3, 3, 30⟩,
  ⟨509, 17, 3, 3, 49⟩,
  ⟨509, 20, 3, 3, 49⟩,
  ⟨509, 21, 3, 4, 66⟩,
  ⟨509, 32, 3, 3, 30⟩,
  ⟨509, 33, 3, 3, 49⟩,
  ⟨509, 36, 3, 3, 49⟩,
  ⟨509, 37, 3, 4, 66⟩,
  ⟨509, 40, 3, 5, 51⟩,
  ⟨509, 41, 3, 5, 66⟩,
  ⟨509, 64, 3, 3, 30⟩,
  ⟨509, 68, 3, 3, 49⟩,
  ⟨509, 72, 3, 5, 51⟩,
  ⟨509, 80, 3, 5, 51⟩,
  ⟨509, 84, 3, 5, 66⟩,
  ⟨509, 128, 3, 3, 30⟩,
  ⟨509, 129, 3, 3, 49⟩,
  ⟨509, 132, 3, 3, 49⟩,
  ⟨509, 133, 3, 5, 66⟩,
  ⟨509, 136, 3, 5, 51⟩,
  ⟨509, 137, 2, 6, 66⟩,
  ⟨509, 144, 3, 5, 51⟩,
  ⟨509, 145, 3, 5, 66⟩,
  ⟨509, 148, 3, 5, 66⟩,
  ⟨509, 149, 3, 6, 78⟩,
  ⟨509, 160, 3, 5, 51⟩,
  ⟨509, 161, 3, 5, 66⟩,
  ⟨509, 164, 3, 5, 66⟩,
  ⟨509, 165, 3, 6, 78⟩,
  ⟨509, 168, 2, 6, 64⟩,
  ⟨509, 169, 2, 6, 74⟩,
  ⟨509, 192, 3, 5, 51⟩,
  ⟨509, 196, 2, 6, 66⟩,
  ⟨509, 200, 2, 6, 60⟩,
  ⟨509, 208, 2, 6, 64⟩,
  ⟨509, 212, 2, 6, 74⟩,
  ⟨509, 256, 3, 3, 30⟩,
  ⟨509, 257, 3, 3, 49⟩,
  ⟨509, 260, 3, 3, 49⟩,
  ⟨509, 261, 3, 5, 66⟩,
  ⟨509, 264, 3, 5, 51⟩,
  ⟨509, 265, 2, 6, 66⟩,
  ⟨509, 272, 3, 5, 51⟩,
  ⟨509, 273, 3, 5, 66⟩,
  ⟨509, 276, 3, 5, 66⟩,
  ⟨509, 277, 3, 6, 78⟩,
  ⟨509, 288, 3, 5, 51⟩,
  ⟨509, 289, 3, 5, 66⟩,
  ⟨509, 292, 3, 5, 66⟩,
  ⟨509, 293, 3, 6, 78⟩,
  ⟨509, 296, 2, 6, 64⟩,
  ⟨509, 297, 2, 6, 74⟩,
  ⟨509, 320, 3, 5, 51⟩,
  ⟨509, 324, 2, 6, 66⟩,
  ⟨509, 328, 2, 6, 60⟩,
  ⟨509, 336, 2, 6, 64⟩,
  ⟨509, 340, 2, 6, 74⟩,
  ⟨509, 384, 2, 6, 50⟩,
  ⟨509, 385, 2, 6, 62⟩,
  ⟨509, 388, 2, 6, 62⟩,
  ⟨509, 389, 2, 6, 72⟩,
  ⟨509, 392, 2, 6, 58⟩,
  ⟨509, 393, 2, 6, 68⟩,
  ⟨509, 400, 2, 6, 60⟩,
  ⟨509, 401, 2, 6, 70⟩,
  ⟨509, 404, 2, 6, 70⟩,
  ⟨509, 416, 2, 6, 60⟩,
  ⟨509, 417, 2, 6, 70⟩,
  ⟨509, 420, 2, 6, 70⟩,
  ⟨509, 424, 2, 8, 70⟩,
  ⟨509, 448, 2, 6, 58⟩,
  ⟨509, 452, 2, 6, 68⟩,
  ⟨509, 456, 2, 8, 68⟩,
  ⟨509, 464, 2, 8, 70⟩]

theorem erdos1011PriceS9A4L7Range509Keys : erdos1011PriceS9A4L7Range509Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range509Domain 509 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range509Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range509Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range509 {R J : Nat}
    (hR : 509 ≤ R ∧ R < 510) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range509Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range509Keys erdos1011PriceS9A4L7Range509Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range509

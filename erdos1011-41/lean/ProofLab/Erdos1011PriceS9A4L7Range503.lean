import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range503Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range503Table : List Erdos1011PriceWitness := [
  ⟨503, 1, 3, 3, 30⟩,
  ⟨503, 2, 3, 3, 30⟩,
  ⟨503, 4, 3, 1, 29⟩,
  ⟨503, 5, 3, 3, 49⟩,
  ⟨503, 16, 3, 1, 29⟩,
  ⟨503, 17, 3, 3, 49⟩,
  ⟨503, 18, 3, 3, 49⟩,
  ⟨503, 20, 3, 3, 49⟩,
  ⟨503, 21, 3, 4, 66⟩,
  ⟨503, 32, 3, 3, 30⟩,
  ⟨503, 33, 3, 5, 51⟩,
  ⟨503, 34, 3, 5, 51⟩,
  ⟨503, 36, 3, 3, 49⟩,
  ⟨503, 37, 3, 5, 66⟩,
  ⟨503, 64, 3, 3, 30⟩,
  ⟨503, 66, 3, 5, 51⟩,
  ⟨503, 68, 3, 3, 49⟩,
  ⟨503, 80, 3, 3, 49⟩,
  ⟨503, 82, 3, 5, 66⟩,
  ⟨503, 84, 3, 4, 66⟩,
  ⟨503, 128, 3, 3, 30⟩,
  ⟨503, 129, 3, 5, 51⟩,
  ⟨503, 130, 3, 5, 51⟩,
  ⟨503, 132, 3, 3, 49⟩,
  ⟨503, 133, 3, 5, 66⟩,
  ⟨503, 144, 3, 3, 49⟩,
  ⟨503, 145, 3, 5, 66⟩,
  ⟨503, 146, 2, 6, 66⟩,
  ⟨503, 148, 3, 5, 66⟩,
  ⟨503, 149, 3, 6, 78⟩,
  ⟨503, 160, 3, 5, 51⟩,
  ⟨503, 161, 2, 6, 64⟩,
  ⟨503, 162, 2, 6, 60⟩,
  ⟨503, 164, 2, 6, 66⟩,
  ⟨503, 165, 2, 6, 74⟩,
  ⟨503, 192, 3, 5, 51⟩,
  ⟨503, 194, 2, 6, 64⟩,
  ⟨503, 196, 3, 5, 66⟩,
  ⟨503, 208, 3, 5, 66⟩,
  ⟨503, 210, 2, 6, 74⟩,
  ⟨503, 212, 3, 6, 78⟩,
  ⟨503, 256, 3, 3, 30⟩,
  ⟨503, 257, 3, 5, 51⟩,
  ⟨503, 258, 3, 5, 51⟩,
  ⟨503, 260, 3, 3, 49⟩,
  ⟨503, 261, 3, 5, 66⟩,
  ⟨503, 272, 3, 3, 49⟩,
  ⟨503, 273, 3, 5, 66⟩,
  ⟨503, 274, 2, 6, 66⟩,
  ⟨503, 276, 3, 5, 66⟩,
  ⟨503, 277, 3, 6, 78⟩,
  ⟨503, 288, 3, 5, 51⟩,
  ⟨503, 289, 2, 6, 64⟩,
  ⟨503, 290, 2, 6, 60⟩,
  ⟨503, 292, 2, 6, 66⟩,
  ⟨503, 293, 2, 6, 74⟩,
  ⟨503, 320, 3, 5, 51⟩,
  ⟨503, 322, 2, 6, 64⟩,
  ⟨503, 324, 3, 5, 66⟩,
  ⟨503, 336, 3, 5, 66⟩,
  ⟨503, 338, 2, 6, 74⟩,
  ⟨503, 340, 3, 6, 78⟩,
  ⟨503, 384, 2, 6, 50⟩,
  ⟨503, 385, 2, 6, 60⟩,
  ⟨503, 386, 2, 6, 58⟩,
  ⟨503, 388, 2, 6, 62⟩,
  ⟨503, 389, 2, 6, 70⟩,
  ⟨503, 400, 2, 6, 62⟩,
  ⟨503, 401, 2, 6, 70⟩,
  ⟨503, 402, 2, 6, 68⟩,
  ⟨503, 404, 2, 6, 72⟩,
  ⟨503, 416, 2, 6, 58⟩,
  ⟨503, 417, 2, 8, 70⟩,
  ⟨503, 418, 2, 8, 68⟩,
  ⟨503, 420, 2, 6, 68⟩,
  ⟨503, 448, 2, 6, 60⟩,
  ⟨503, 450, 2, 8, 70⟩,
  ⟨503, 452, 2, 6, 70⟩,
  ⟨503, 464, 2, 6, 70⟩]

theorem erdos1011PriceS9A4L7Range503Keys : erdos1011PriceS9A4L7Range503Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range503Domain 503 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range503Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range503Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range503 {R J : Nat}
    (hR : 503 ≤ R ∧ R < 504) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range503Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range503Keys erdos1011PriceS9A4L7Range503Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range503

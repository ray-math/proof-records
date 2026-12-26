import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range494Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range494Table : List Erdos1011PriceWitness := [
  ⟨494, 2, 4, 2, 28⟩,
  ⟨494, 4, 4, 4, 28⟩,
  ⟨494, 8, 4, 2, 28⟩,
  ⟨494, 10, 3, 4, 48⟩,
  ⟨494, 32, 4, 4, 28⟩,
  ⟨494, 34, 3, 5, 50⟩,
  ⟨494, 36, 3, 5, 50⟩,
  ⟨494, 40, 3, 5, 50⟩,
  ⟨494, 42, 3, 5, 62⟩,
  ⟨494, 64, 4, 4, 28⟩,
  ⟨494, 66, 3, 5, 50⟩,
  ⟨494, 68, 3, 5, 50⟩,
  ⟨494, 72, 3, 5, 50⟩,
  ⟨494, 74, 3, 5, 62⟩,
  ⟨494, 96, 3, 5, 50⟩,
  ⟨494, 98, 3, 6, 65⟩,
  ⟨494, 100, 3, 7, 65⟩,
  ⟨494, 104, 3, 6, 65⟩,
  ⟨494, 106, 3, 7, 73⟩,
  ⟨494, 128, 4, 4, 28⟩,
  ⟨494, 130, 3, 5, 50⟩,
  ⟨494, 132, 3, 5, 50⟩,
  ⟨494, 136, 3, 5, 50⟩,
  ⟨494, 138, 3, 5, 62⟩,
  ⟨494, 160, 3, 5, 50⟩,
  ⟨494, 162, 3, 6, 65⟩,
  ⟨494, 164, 3, 7, 65⟩,
  ⟨494, 168, 3, 6, 65⟩,
  ⟨494, 170, 3, 7, 73⟩,
  ⟨494, 192, 3, 5, 50⟩,
  ⟨494, 194, 3, 6, 65⟩,
  ⟨494, 196, 3, 7, 65⟩,
  ⟨494, 200, 3, 6, 65⟩,
  ⟨494, 202, 3, 7, 73⟩,
  ⟨494, 224, 3, 7, 65⟩,
  ⟨494, 226, 2, 8, 74⟩,
  ⟨494, 228, 2, 8, 72⟩,
  ⟨494, 232, 2, 8, 74⟩,
  ⟨494, 234, 2, 8, 78⟩,
  ⟨494, 256, 4, 4, 28⟩,
  ⟨494, 258, 3, 5, 50⟩,
  ⟨494, 260, 3, 5, 50⟩,
  ⟨494, 264, 3, 5, 50⟩,
  ⟨494, 266, 3, 5, 62⟩,
  ⟨494, 288, 3, 5, 50⟩,
  ⟨494, 290, 3, 6, 65⟩,
  ⟨494, 292, 3, 7, 65⟩,
  ⟨494, 296, 3, 6, 65⟩,
  ⟨494, 298, 3, 7, 73⟩,
  ⟨494, 320, 3, 5, 50⟩,
  ⟨494, 322, 3, 6, 65⟩,
  ⟨494, 324, 3, 7, 65⟩,
  ⟨494, 328, 3, 6, 65⟩,
  ⟨494, 330, 3, 7, 73⟩,
  ⟨494, 352, 3, 7, 65⟩,
  ⟨494, 354, 2, 8, 74⟩,
  ⟨494, 356, 2, 8, 72⟩,
  ⟨494, 360, 2, 8, 74⟩,
  ⟨494, 362, 2, 8, 78⟩,
  ⟨494, 384, 3, 5, 50⟩,
  ⟨494, 386, 3, 6, 65⟩,
  ⟨494, 388, 3, 7, 65⟩,
  ⟨494, 392, 3, 6, 65⟩,
  ⟨494, 394, 3, 7, 73⟩,
  ⟨494, 416, 3, 7, 65⟩,
  ⟨494, 418, 2, 8, 74⟩,
  ⟨494, 420, 2, 8, 72⟩,
  ⟨494, 424, 2, 8, 74⟩,
  ⟨494, 426, 2, 8, 78⟩,
  ⟨494, 448, 3, 7, 65⟩,
  ⟨494, 450, 2, 8, 74⟩,
  ⟨494, 452, 2, 8, 72⟩,
  ⟨494, 456, 2, 8, 74⟩,
  ⟨494, 458, 2, 8, 78⟩,
  ⟨494, 480, 0, 10, 66⟩,
  ⟨494, 482, 0, 10, 66⟩,
  ⟨494, 484, 0, 10, 66⟩,
  ⟨494, 488, 0, 10, 66⟩]

theorem erdos1011PriceS9A5L5Range494Keys : erdos1011PriceS9A5L5Range494Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range494Domain 494 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range494Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range494Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range494 {R J : Nat}
    (hR : 494 ≤ R ∧ R < 495) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range494Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range494Keys erdos1011PriceS9A5L5Range494Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range494

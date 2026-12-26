import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range483Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range483Table : List Erdos1011PriceWitness := [
  ⟨483, 1, 6, 6, 44⟩,
  ⟨483, 2, 6, 6, 44⟩,
  ⟨483, 32, 6, 6, 44⟩,
  ⟨483, 33, 6, 8, 70⟩,
  ⟨483, 34, 6, 8, 70⟩,
  ⟨483, 64, 6, 6, 44⟩,
  ⟨483, 65, 6, 8, 70⟩,
  ⟨483, 66, 6, 8, 70⟩,
  ⟨483, 96, 6, 8, 68⟩,
  ⟨483, 97, 6, 8, 82⟩,
  ⟨483, 98, 6, 8, 82⟩,
  ⟨483, 128, 6, 6, 44⟩,
  ⟨483, 129, 6, 8, 70⟩,
  ⟨483, 130, 6, 8, 70⟩,
  ⟨483, 160, 6, 8, 68⟩,
  ⟨483, 161, 6, 8, 82⟩,
  ⟨483, 162, 6, 8, 82⟩,
  ⟨483, 192, 6, 8, 68⟩,
  ⟨483, 193, 6, 8, 82⟩,
  ⟨483, 194, 6, 8, 82⟩,
  ⟨483, 224, 4, 8, 80⟩,
  ⟨483, 225, 4, 8, 80⟩,
  ⟨483, 226, 4, 8, 80⟩,
  ⟨483, 256, 6, 6, 44⟩,
  ⟨483, 257, 6, 8, 70⟩,
  ⟨483, 258, 6, 8, 70⟩,
  ⟨483, 288, 6, 8, 68⟩,
  ⟨483, 289, 6, 8, 82⟩,
  ⟨483, 290, 6, 8, 82⟩,
  ⟨483, 320, 6, 8, 68⟩,
  ⟨483, 321, 6, 8, 82⟩,
  ⟨483, 322, 6, 8, 82⟩,
  ⟨483, 352, 4, 8, 80⟩,
  ⟨483, 353, 4, 8, 80⟩,
  ⟨483, 354, 4, 8, 80⟩,
  ⟨483, 384, 6, 8, 68⟩,
  ⟨483, 385, 6, 8, 82⟩,
  ⟨483, 386, 6, 8, 82⟩,
  ⟨483, 416, 4, 8, 80⟩,
  ⟨483, 417, 4, 8, 80⟩,
  ⟨483, 418, 4, 8, 80⟩,
  ⟨483, 448, 4, 8, 80⟩,
  ⟨483, 449, 4, 8, 80⟩,
  ⟨483, 450, 4, 8, 80⟩,
  ⟨483, 480, 4, 8, 72⟩,
  ⟨484, 4, 8, 6, 38⟩,
  ⟨484, 32, 8, 8, 40⟩,
  ⟨484, 36, 8, 8, 64⟩,
  ⟨484, 64, 8, 8, 40⟩,
  ⟨484, 68, 8, 8, 64⟩,
  ⟨484, 96, 6, 8, 64⟩,
  ⟨484, 100, 6, 8, 72⟩,
  ⟨484, 128, 8, 8, 40⟩,
  ⟨484, 132, 8, 8, 64⟩,
  ⟨484, 160, 6, 8, 64⟩,
  ⟨484, 164, 6, 8, 72⟩,
  ⟨484, 192, 6, 8, 64⟩,
  ⟨484, 196, 6, 8, 72⟩,
  ⟨484, 224, 6, 8, 66⟩,
  ⟨484, 228, 6, 8, 62⟩,
  ⟨484, 256, 8, 8, 40⟩,
  ⟨484, 260, 8, 8, 64⟩,
  ⟨484, 288, 6, 8, 64⟩,
  ⟨484, 292, 6, 8, 72⟩,
  ⟨484, 320, 6, 8, 64⟩,
  ⟨484, 324, 6, 8, 72⟩,
  ⟨484, 352, 6, 8, 66⟩,
  ⟨484, 356, 6, 8, 62⟩,
  ⟨484, 384, 6, 8, 64⟩,
  ⟨484, 388, 6, 8, 72⟩,
  ⟨484, 416, 6, 8, 66⟩,
  ⟨484, 420, 6, 8, 62⟩,
  ⟨484, 448, 6, 8, 66⟩,
  ⟨484, 452, 6, 8, 62⟩,
  ⟨484, 480, 4, 8, 52⟩]

theorem erdos1011PriceS10A4L5Range483Keys : erdos1011PriceS10A4L5Range483Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range483Domain 483 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range483Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range483Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range483 {R J : Nat}
    (hR : 483 ≤ R ∧ R < 485) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range483Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range483Keys erdos1011PriceS10A4L5Range483Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range483

import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range487Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range487Table : List Erdos1011PriceWitness := [
  ⟨487, 1, 6, 6, 42⟩,
  ⟨487, 2, 6, 6, 42⟩,
  ⟨487, 4, 6, 4, 42⟩,
  ⟨487, 5, 4, 6, 72⟩,
  ⟨487, 32, 6, 4, 42⟩,
  ⟨487, 33, 4, 6, 72⟩,
  ⟨487, 34, 4, 6, 72⟩,
  ⟨487, 36, 4, 6, 72⟩,
  ⟨487, 37, 4, 6, 88⟩,
  ⟨487, 64, 6, 6, 42⟩,
  ⟨487, 66, 4, 6, 72⟩,
  ⟨487, 68, 4, 6, 72⟩,
  ⟨487, 128, 6, 6, 42⟩,
  ⟨487, 129, 4, 6, 72⟩,
  ⟨487, 130, 4, 6, 72⟩,
  ⟨487, 132, 4, 6, 72⟩,
  ⟨487, 133, 4, 8, 86⟩,
  ⟨487, 160, 4, 6, 72⟩,
  ⟨487, 161, 4, 8, 86⟩,
  ⟨487, 162, 4, 8, 86⟩,
  ⟨487, 164, 4, 6, 88⟩,
  ⟨487, 165, 4, 8, 92⟩,
  ⟨487, 192, 4, 6, 72⟩,
  ⟨487, 194, 4, 8, 84⟩,
  ⟨487, 196, 4, 8, 86⟩,
  ⟨487, 256, 6, 6, 42⟩,
  ⟨487, 257, 4, 6, 72⟩,
  ⟨487, 258, 4, 6, 72⟩,
  ⟨487, 260, 4, 6, 72⟩,
  ⟨487, 261, 4, 8, 86⟩,
  ⟨487, 288, 4, 6, 72⟩,
  ⟨487, 289, 4, 8, 86⟩,
  ⟨487, 290, 4, 8, 86⟩,
  ⟨487, 292, 4, 6, 88⟩,
  ⟨487, 293, 4, 8, 92⟩,
  ⟨487, 320, 4, 6, 72⟩,
  ⟨487, 322, 4, 8, 84⟩,
  ⟨487, 324, 4, 8, 86⟩,
  ⟨487, 384, 4, 6, 72⟩,
  ⟨487, 385, 4, 8, 84⟩,
  ⟨487, 386, 4, 8, 84⟩,
  ⟨487, 388, 4, 8, 86⟩,
  ⟨487, 389, 4, 8, 90⟩,
  ⟨487, 416, 4, 8, 86⟩,
  ⟨487, 417, 4, 8, 90⟩,
  ⟨487, 418, 4, 8, 90⟩,
  ⟨487, 420, 4, 8, 92⟩,
  ⟨487, 448, 4, 8, 84⟩,
  ⟨487, 450, 4, 8, 88⟩,
  ⟨487, 452, 4, 8, 90⟩,
  ⟨488, 8, 8, 6, 38⟩,
  ⟨488, 32, 8, 6, 40⟩,
  ⟨488, 40, 8, 8, 64⟩,
  ⟨488, 64, 8, 8, 40⟩,
  ⟨488, 72, 8, 8, 64⟩,
  ⟨488, 128, 8, 8, 40⟩,
  ⟨488, 136, 8, 8, 64⟩,
  ⟨488, 160, 8, 8, 64⟩,
  ⟨488, 168, 8, 8, 72⟩,
  ⟨488, 192, 6, 8, 64⟩,
  ⟨488, 200, 6, 8, 72⟩,
  ⟨488, 256, 8, 8, 40⟩,
  ⟨488, 264, 8, 8, 64⟩,
  ⟨488, 288, 8, 8, 64⟩,
  ⟨488, 296, 8, 8, 72⟩,
  ⟨488, 320, 6, 8, 64⟩,
  ⟨488, 328, 6, 8, 72⟩,
  ⟨488, 384, 6, 8, 58⟩,
  ⟨488, 392, 6, 8, 66⟩,
  ⟨488, 416, 6, 8, 64⟩,
  ⟨488, 424, 6, 8, 60⟩,
  ⟨488, 448, 6, 8, 62⟩,
  ⟨488, 456, 6, 8, 58⟩]

theorem erdos1011PriceS10A4L7Range487Keys : erdos1011PriceS10A4L7Range487Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range487Domain 487 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range487Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range487Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range487 {R J : Nat}
    (hR : 487 ≤ R ∧ R < 489) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range487Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range487Keys erdos1011PriceS10A4L7Range487Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range487

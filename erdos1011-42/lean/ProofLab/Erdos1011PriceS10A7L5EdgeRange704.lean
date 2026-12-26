import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange704Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange704Table : List Erdos1011PriceWitness := [
  ⟨704, 64, 10, 10, 30⟩,
  ⟨704, 128, 10, 10, 30⟩,
  ⟨704, 192, 10, 12, 44⟩,
  ⟨704, 512, 10, 10, 30⟩,
  ⟨704, 576, 10, 12, 44⟩,
  ⟨704, 640, 10, 12, 44⟩,
  ⟨704, 704, 0, 14, 42⟩,
  ⟨705, 1, 10, 8, 38⟩,
  ⟨705, 64, 10, 10, 40⟩,
  ⟨705, 65, 10, 10, 60⟩,
  ⟨705, 128, 10, 10, 40⟩,
  ⟨705, 129, 10, 10, 60⟩,
  ⟨705, 192, 8, 12, 62⟩,
  ⟨705, 193, 8, 12, 66⟩,
  ⟨705, 512, 10, 10, 40⟩,
  ⟨705, 513, 10, 10, 60⟩,
  ⟨705, 576, 8, 12, 62⟩,
  ⟨705, 577, 8, 12, 66⟩,
  ⟨705, 640, 8, 12, 62⟩,
  ⟨705, 641, 8, 12, 66⟩,
  ⟨705, 704, 6, 12, 64⟩,
  ⟨705, 705, 0, 14, 56⟩,
  ⟨706, 2, 10, 8, 38⟩,
  ⟨706, 64, 10, 10, 40⟩,
  ⟨706, 66, 10, 10, 60⟩,
  ⟨706, 128, 10, 10, 40⟩,
  ⟨706, 130, 10, 10, 60⟩,
  ⟨706, 192, 8, 12, 62⟩,
  ⟨706, 194, 8, 12, 66⟩,
  ⟨706, 512, 10, 10, 40⟩,
  ⟨706, 514, 10, 10, 60⟩,
  ⟨706, 576, 8, 12, 62⟩,
  ⟨706, 578, 8, 12, 66⟩,
  ⟨706, 640, 8, 12, 62⟩,
  ⟨706, 642, 8, 12, 66⟩,
  ⟨706, 704, 6, 12, 64⟩,
  ⟨706, 706, 0, 14, 56⟩,
  ⟨707, 1, 8, 8, 46⟩,
  ⟨707, 2, 8, 8, 46⟩,
  ⟨707, 64, 8, 8, 46⟩,
  ⟨707, 65, 8, 10, 72⟩,
  ⟨707, 66, 8, 10, 72⟩,
  ⟨707, 128, 8, 8, 46⟩,
  ⟨707, 129, 8, 10, 72⟩,
  ⟨707, 130, 8, 10, 72⟩,
  ⟨707, 192, 8, 10, 72⟩,
  ⟨707, 193, 8, 10, 86⟩,
  ⟨707, 194, 8, 10, 86⟩,
  ⟨707, 512, 8, 8, 46⟩,
  ⟨707, 513, 8, 10, 72⟩,
  ⟨707, 514, 8, 10, 72⟩,
  ⟨707, 576, 8, 10, 72⟩,
  ⟨707, 577, 8, 10, 86⟩,
  ⟨707, 578, 8, 10, 86⟩,
  ⟨707, 640, 8, 10, 72⟩,
  ⟨707, 641, 8, 10, 86⟩,
  ⟨707, 642, 8, 10, 86⟩,
  ⟨707, 704, 6, 12, 82⟩,
  ⟨707, 705, 6, 12, 82⟩,
  ⟨707, 706, 6, 12, 82⟩,
  ⟨708, 4, 10, 8, 38⟩,
  ⟨708, 64, 10, 10, 40⟩,
  ⟨708, 68, 10, 10, 60⟩,
  ⟨708, 128, 10, 10, 40⟩,
  ⟨708, 132, 10, 10, 60⟩,
  ⟨708, 192, 8, 12, 62⟩,
  ⟨708, 196, 8, 12, 66⟩,
  ⟨708, 512, 10, 10, 40⟩,
  ⟨708, 516, 10, 10, 60⟩,
  ⟨708, 576, 8, 12, 62⟩,
  ⟨708, 580, 8, 12, 66⟩,
  ⟨708, 640, 8, 12, 62⟩,
  ⟨708, 644, 8, 12, 66⟩,
  ⟨708, 704, 6, 12, 64⟩,
  ⟨708, 708, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange704Keys : erdos1011PriceS10A7L5EdgeRange704Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange704Domain 704 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange704Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange704Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange704 {R J : Nat}
    (hR : 704 ≤ R ∧ R < 709) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange704Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange704Keys erdos1011PriceS10A7L5EdgeRange704Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange704

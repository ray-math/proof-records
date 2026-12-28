import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange704Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange704Table : List Erdos1011PriceWitness := [
  ⟨704, 64, 10, 8, 28⟩,
  ⟨704, 128, 10, 10, 30⟩,
  ⟨704, 192, 10, 10, 40⟩,
  ⟨704, 512, 10, 10, 30⟩,
  ⟨704, 576, 10, 10, 40⟩,
  ⟨704, 640, 8, 12, 40⟩,
  ⟨704, 704, 0, 12, 36⟩,
  ⟨705, 1, 8, 8, 36⟩,
  ⟨705, 64, 8, 8, 36⟩,
  ⟨705, 128, 8, 8, 36⟩,
  ⟨705, 129, 8, 10, 54⟩,
  ⟨705, 192, 8, 10, 54⟩,
  ⟨705, 512, 8, 8, 36⟩,
  ⟨705, 513, 8, 10, 54⟩,
  ⟨705, 576, 8, 10, 54⟩,
  ⟨705, 640, 8, 10, 54⟩,
  ⟨705, 641, 6, 12, 60⟩,
  ⟨705, 704, 6, 12, 60⟩,
  ⟨706, 2, 10, 6, 38⟩,
  ⟨706, 64, 10, 6, 38⟩,
  ⟨706, 66, 10, 8, 56⟩,
  ⟨706, 128, 8, 10, 40⟩,
  ⟨706, 130, 8, 10, 58⟩,
  ⟨706, 192, 8, 10, 58⟩,
  ⟨706, 194, 8, 10, 60⟩,
  ⟨706, 512, 8, 10, 40⟩,
  ⟨706, 514, 8, 10, 58⟩,
  ⟨706, 576, 8, 10, 58⟩,
  ⟨706, 578, 8, 10, 60⟩,
  ⟨706, 640, 6, 12, 52⟩,
  ⟨706, 642, 6, 12, 56⟩,
  ⟨706, 704, 6, 12, 56⟩,
  ⟨706, 706, 0, 12, 48⟩,
  ⟨707, 1, 8, 8, 40⟩,
  ⟨707, 2, 8, 6, 40⟩,
  ⟨707, 64, 8, 6, 40⟩,
  ⟨707, 66, 8, 8, 64⟩,
  ⟨707, 128, 8, 8, 40⟩,
  ⟨707, 129, 6, 10, 66⟩,
  ⟨707, 130, 8, 8, 66⟩,
  ⟨707, 192, 8, 8, 66⟩,
  ⟨707, 194, 6, 10, 78⟩,
  ⟨707, 512, 8, 8, 40⟩,
  ⟨707, 513, 6, 10, 66⟩,
  ⟨707, 514, 8, 8, 66⟩,
  ⟨707, 576, 8, 8, 66⟩,
  ⟨707, 578, 6, 10, 78⟩,
  ⟨707, 640, 6, 10, 66⟩,
  ⟨707, 641, 6, 10, 76⟩,
  ⟨707, 642, 6, 10, 76⟩,
  ⟨707, 704, 6, 10, 76⟩,
  ⟨707, 706, 6, 10, 78⟩,
  ⟨708, 4, 10, 8, 38⟩,
  ⟨708, 64, 10, 8, 38⟩,
  ⟨708, 68, 8, 8, 56⟩,
  ⟨708, 128, 8, 10, 38⟩,
  ⟨708, 132, 8, 10, 56⟩,
  ⟨708, 192, 8, 10, 56⟩,
  ⟨708, 196, 8, 10, 58⟩,
  ⟨708, 512, 8, 10, 38⟩,
  ⟨708, 516, 8, 10, 56⟩,
  ⟨708, 576, 8, 10, 56⟩,
  ⟨708, 580, 8, 10, 58⟩,
  ⟨708, 640, 6, 10, 56⟩,
  ⟨708, 644, 6, 12, 58⟩,
  ⟨708, 704, 6, 12, 58⟩,
  ⟨708, 708, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange704Keys : erdos1011PriceS10A6L7EdgeRange704Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange704Domain 704 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange704Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange704Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange704 {R J : Nat}
    (hR : 704 ≤ R ∧ R < 709) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange704Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange704Keys erdos1011PriceS10A6L7EdgeRange704Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange704

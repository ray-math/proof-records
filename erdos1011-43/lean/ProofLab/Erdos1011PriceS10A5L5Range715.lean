import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range715Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range715Table : List Erdos1011PriceWitness := [
  ⟨715, 1, 8, 6, 54⟩,
  ⟨715, 2, 8, 6, 54⟩,
  ⟨715, 8, 8, 4, 52⟩,
  ⟨715, 9, 8, 6, 86⟩,
  ⟨715, 10, 8, 6, 86⟩,
  ⟨715, 64, 8, 8, 54⟩,
  ⟨715, 65, 8, 8, 88⟩,
  ⟨715, 66, 8, 8, 88⟩,
  ⟨715, 72, 8, 8, 86⟩,
  ⟨715, 73, 8, 8, 106⟩,
  ⟨715, 74, 8, 8, 106⟩,
  ⟨715, 128, 8, 8, 54⟩,
  ⟨715, 129, 8, 8, 88⟩,
  ⟨715, 130, 8, 8, 88⟩,
  ⟨715, 136, 8, 8, 86⟩,
  ⟨715, 137, 8, 8, 106⟩,
  ⟨715, 138, 8, 8, 106⟩,
  ⟨715, 192, 6, 10, 84⟩,
  ⟨715, 193, 6, 10, 98⟩,
  ⟨715, 194, 6, 10, 98⟩,
  ⟨715, 200, 6, 10, 100⟩,
  ⟨715, 201, 6, 10, 102⟩,
  ⟨715, 202, 6, 10, 102⟩,
  ⟨715, 512, 8, 8, 54⟩,
  ⟨715, 513, 8, 8, 88⟩,
  ⟨715, 514, 8, 8, 88⟩,
  ⟨715, 520, 8, 8, 86⟩,
  ⟨715, 521, 8, 8, 106⟩,
  ⟨715, 522, 8, 8, 106⟩,
  ⟨715, 576, 6, 10, 84⟩,
  ⟨715, 577, 6, 10, 98⟩,
  ⟨715, 578, 6, 10, 98⟩,
  ⟨715, 584, 6, 10, 100⟩,
  ⟨715, 585, 6, 10, 102⟩,
  ⟨715, 586, 6, 10, 102⟩,
  ⟨715, 640, 6, 10, 84⟩,
  ⟨715, 641, 6, 10, 98⟩,
  ⟨715, 642, 6, 10, 98⟩,
  ⟨715, 648, 6, 10, 100⟩,
  ⟨715, 649, 6, 10, 102⟩,
  ⟨715, 650, 6, 10, 102⟩,
  ⟨715, 704, 4, 10, 88⟩,
  ⟨715, 705, 4, 10, 84⟩,
  ⟨715, 706, 4, 10, 84⟩,
  ⟨715, 712, 4, 10, 92⟩,
  ⟨715, 713, 4, 10, 80⟩,
  ⟨715, 714, 4, 10, 80⟩,
  ⟨716, 4, 8, 8, 46⟩,
  ⟨716, 8, 8, 8, 46⟩,
  ⟨716, 64, 8, 8, 46⟩,
  ⟨716, 68, 8, 10, 72⟩,
  ⟨716, 72, 8, 10, 72⟩,
  ⟨716, 128, 8, 8, 46⟩,
  ⟨716, 132, 8, 10, 72⟩,
  ⟨716, 136, 8, 10, 72⟩,
  ⟨716, 192, 8, 10, 70⟩,
  ⟨716, 196, 8, 10, 80⟩,
  ⟨716, 200, 8, 10, 80⟩,
  ⟨716, 512, 8, 8, 46⟩,
  ⟨716, 516, 8, 10, 72⟩,
  ⟨716, 520, 8, 10, 72⟩,
  ⟨716, 576, 8, 10, 70⟩,
  ⟨716, 580, 8, 10, 80⟩,
  ⟨716, 584, 8, 10, 80⟩,
  ⟨716, 640, 8, 10, 70⟩,
  ⟨716, 644, 8, 10, 80⟩,
  ⟨716, 648, 8, 10, 80⟩,
  ⟨716, 704, 6, 10, 74⟩,
  ⟨716, 708, 6, 10, 68⟩,
  ⟨716, 712, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L5Range715Keys : erdos1011PriceS10A5L5Range715Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range715Domain 715 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range715Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range715Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range715 {R J : Nat}
    (hR : 715 ≤ R ∧ R < 717) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range715Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range715Keys erdos1011PriceS10A5L5Range715Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range715

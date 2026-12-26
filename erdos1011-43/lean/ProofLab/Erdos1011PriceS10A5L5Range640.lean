import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range640Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range640Table : List Erdos1011PriceWitness := [
  ⟨640, 128, 10, 10, 20⟩,
  ⟨640, 512, 10, 10, 20⟩,
  ⟨640, 640, 0, 10, 20⟩,
  ⟨641, 1, 10, 10, 30⟩,
  ⟨641, 128, 10, 10, 30⟩,
  ⟨641, 129, 10, 10, 40⟩,
  ⟨641, 512, 10, 10, 30⟩,
  ⟨641, 513, 10, 10, 40⟩,
  ⟨641, 640, 8, 10, 40⟩,
  ⟨641, 641, 0, 10, 30⟩,
  ⟨642, 2, 10, 10, 30⟩,
  ⟨642, 128, 10, 10, 30⟩,
  ⟨642, 130, 10, 10, 40⟩,
  ⟨642, 512, 10, 10, 30⟩,
  ⟨642, 514, 10, 10, 40⟩,
  ⟨642, 640, 8, 10, 40⟩,
  ⟨642, 642, 0, 10, 30⟩,
  ⟨643, 1, 10, 10, 40⟩,
  ⟨643, 2, 10, 10, 40⟩,
  ⟨643, 128, 10, 10, 40⟩,
  ⟨643, 129, 10, 10, 60⟩,
  ⟨643, 130, 10, 10, 60⟩,
  ⟨643, 512, 10, 10, 40⟩,
  ⟨643, 513, 10, 10, 60⟩,
  ⟨643, 514, 10, 10, 60⟩,
  ⟨643, 640, 8, 10, 60⟩,
  ⟨643, 641, 8, 10, 58⟩,
  ⟨643, 642, 8, 10, 58⟩,
  ⟨644, 4, 10, 10, 30⟩,
  ⟨644, 128, 10, 10, 30⟩,
  ⟨644, 132, 10, 10, 40⟩,
  ⟨644, 512, 10, 10, 30⟩,
  ⟨644, 516, 10, 10, 40⟩,
  ⟨644, 640, 8, 10, 40⟩,
  ⟨644, 644, 0, 10, 30⟩,
  ⟨645, 1, 10, 8, 40⟩,
  ⟨645, 4, 10, 8, 40⟩,
  ⟨645, 5, 10, 10, 60⟩,
  ⟨645, 128, 10, 10, 40⟩,
  ⟨645, 129, 10, 10, 60⟩,
  ⟨645, 132, 10, 10, 60⟩,
  ⟨645, 133, 10, 10, 60⟩,
  ⟨645, 512, 10, 10, 40⟩,
  ⟨645, 513, 10, 10, 60⟩,
  ⟨645, 516, 10, 10, 60⟩,
  ⟨645, 517, 10, 10, 60⟩,
  ⟨645, 640, 8, 10, 56⟩,
  ⟨645, 641, 8, 10, 56⟩,
  ⟨645, 644, 8, 10, 56⟩,
  ⟨645, 645, 0, 10, 40⟩,
  ⟨646, 2, 10, 10, 40⟩,
  ⟨646, 4, 10, 10, 40⟩,
  ⟨646, 128, 10, 10, 40⟩,
  ⟨646, 130, 10, 10, 60⟩,
  ⟨646, 132, 10, 10, 60⟩,
  ⟨646, 512, 10, 10, 40⟩,
  ⟨646, 514, 10, 10, 60⟩,
  ⟨646, 516, 10, 10, 60⟩,
  ⟨646, 640, 8, 10, 60⟩,
  ⟨646, 642, 8, 10, 58⟩,
  ⟨646, 644, 8, 10, 58⟩,
  ⟨647, 1, 10, 8, 50⟩,
  ⟨647, 2, 10, 10, 50⟩,
  ⟨647, 4, 10, 8, 50⟩,
  ⟨647, 5, 8, 10, 80⟩,
  ⟨647, 128, 10, 10, 50⟩,
  ⟨647, 129, 8, 10, 78⟩,
  ⟨647, 130, 8, 10, 76⟩,
  ⟨647, 132, 8, 10, 78⟩,
  ⟨647, 133, 8, 10, 86⟩,
  ⟨647, 512, 10, 10, 50⟩,
  ⟨647, 513, 8, 10, 78⟩,
  ⟨647, 514, 8, 10, 76⟩,
  ⟨647, 516, 8, 10, 78⟩,
  ⟨647, 517, 8, 10, 86⟩,
  ⟨647, 640, 8, 10, 76⟩,
  ⟨647, 641, 8, 10, 84⟩,
  ⟨647, 642, 8, 10, 82⟩,
  ⟨647, 644, 8, 10, 84⟩,
  ⟨647, 645, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L5Range640Keys : erdos1011PriceS10A5L5Range640Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range640Domain 640 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range640Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range640Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range640 {R J : Nat}
    (hR : 640 ≤ R ∧ R < 648) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range640Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range640Keys erdos1011PriceS10A5L5Range640Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range640

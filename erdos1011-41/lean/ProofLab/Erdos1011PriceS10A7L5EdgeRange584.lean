import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange584Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange584Table : List Erdos1011PriceWitness := [
  ⟨584, 8, 10, 10, 42⟩,
  ⟨584, 64, 10, 12, 38⟩,
  ⟨584, 72, 10, 12, 50⟩,
  ⟨584, 512, 10, 12, 38⟩,
  ⟨584, 520, 10, 12, 50⟩,
  ⟨584, 576, 8, 14, 48⟩,
  ⟨584, 584, 0, 14, 42⟩,
  ⟨585, 1, 10, 8, 48⟩,
  ⟨585, 8, 10, 8, 48⟩,
  ⟨585, 9, 10, 10, 68⟩,
  ⟨585, 64, 10, 12, 46⟩,
  ⟨585, 65, 10, 12, 68⟩,
  ⟨585, 72, 10, 12, 68⟩,
  ⟨585, 73, 10, 12, 70⟩,
  ⟨585, 512, 10, 12, 46⟩,
  ⟨585, 513, 10, 12, 68⟩,
  ⟨585, 520, 10, 12, 68⟩,
  ⟨585, 521, 10, 12, 70⟩,
  ⟨585, 576, 8, 12, 64⟩,
  ⟨585, 577, 8, 12, 68⟩,
  ⟨585, 584, 8, 12, 68⟩,
  ⟨585, 585, 0, 14, 56⟩,
  ⟨586, 2, 10, 8, 48⟩,
  ⟨586, 8, 10, 8, 48⟩,
  ⟨586, 10, 10, 10, 68⟩,
  ⟨586, 64, 10, 12, 46⟩,
  ⟨586, 66, 10, 12, 68⟩,
  ⟨586, 72, 10, 12, 68⟩,
  ⟨586, 74, 10, 12, 70⟩,
  ⟨586, 512, 10, 12, 46⟩,
  ⟨586, 514, 10, 12, 68⟩,
  ⟨586, 520, 10, 12, 68⟩,
  ⟨586, 522, 10, 12, 70⟩,
  ⟨586, 576, 8, 12, 64⟩,
  ⟨586, 578, 8, 12, 68⟩,
  ⟨586, 584, 8, 12, 68⟩,
  ⟨586, 586, 0, 14, 56⟩,
  ⟨587, 1, 10, 8, 54⟩,
  ⟨587, 2, 10, 8, 54⟩,
  ⟨587, 8, 10, 6, 52⟩,
  ⟨587, 9, 10, 8, 84⟩,
  ⟨587, 10, 10, 8, 84⟩,
  ⟨587, 64, 10, 10, 54⟩,
  ⟨587, 65, 10, 10, 86⟩,
  ⟨587, 66, 10, 10, 86⟩,
  ⟨587, 72, 10, 10, 84⟩,
  ⟨587, 73, 10, 10, 98⟩,
  ⟨587, 74, 10, 10, 98⟩,
  ⟨587, 512, 10, 10, 54⟩,
  ⟨587, 513, 10, 10, 86⟩,
  ⟨587, 514, 10, 10, 86⟩,
  ⟨587, 520, 10, 10, 84⟩,
  ⟨587, 521, 10, 10, 98⟩,
  ⟨587, 522, 10, 10, 98⟩,
  ⟨587, 576, 8, 12, 78⟩,
  ⟨587, 577, 6, 12, 90⟩,
  ⟨587, 578, 6, 12, 90⟩,
  ⟨587, 584, 8, 12, 90⟩,
  ⟨587, 585, 8, 12, 88⟩,
  ⟨587, 586, 8, 12, 88⟩,
  ⟨588, 4, 10, 10, 44⟩,
  ⟨588, 8, 10, 10, 44⟩,
  ⟨588, 64, 10, 10, 44⟩,
  ⟨588, 68, 10, 12, 66⟩,
  ⟨588, 72, 10, 12, 66⟩,
  ⟨588, 512, 10, 10, 44⟩,
  ⟨588, 516, 10, 12, 66⟩,
  ⟨588, 520, 10, 12, 66⟩,
  ⟨588, 576, 8, 12, 66⟩,
  ⟨588, 580, 8, 12, 70⟩,
  ⟨588, 584, 8, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange584Keys : erdos1011PriceS10A7L5EdgeRange584Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange584Domain 584 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange584Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange584Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange584 {R J : Nat}
    (hR : 584 ≤ R ∧ R < 589) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange584Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange584Keys erdos1011PriceS10A7L5EdgeRange584Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange584

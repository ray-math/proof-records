import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range194Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range194Table : List Erdos1011PriceWitness := [
  ⟨194, 2, 10, 8, 30⟩,
  ⟨194, 64, 10, 8, 30⟩,
  ⟨194, 66, 10, 10, 40⟩,
  ⟨194, 128, 8, 10, 30⟩,
  ⟨194, 130, 8, 10, 38⟩,
  ⟨194, 192, 8, 10, 38⟩,
  ⟨194, 194, 0, 10, 30⟩,
  ⟨195, 1, 10, 10, 40⟩,
  ⟨195, 2, 10, 8, 40⟩,
  ⟨195, 64, 10, 8, 40⟩,
  ⟨195, 66, 10, 10, 60⟩,
  ⟨195, 128, 10, 10, 40⟩,
  ⟨195, 129, 8, 10, 56⟩,
  ⟨195, 130, 8, 10, 60⟩,
  ⟨195, 192, 8, 10, 60⟩,
  ⟨195, 194, 8, 10, 60⟩,
  ⟨196, 4, 10, 10, 30⟩,
  ⟨196, 64, 10, 10, 30⟩,
  ⟨196, 68, 10, 10, 40⟩,
  ⟨196, 128, 10, 10, 30⟩,
  ⟨196, 132, 8, 10, 40⟩,
  ⟨196, 192, 8, 10, 40⟩,
  ⟨196, 196, 0, 10, 30⟩,
  ⟨197, 1, 10, 8, 40⟩,
  ⟨197, 4, 10, 8, 38⟩,
  ⟨197, 5, 10, 10, 60⟩,
  ⟨197, 64, 10, 10, 40⟩,
  ⟨197, 68, 10, 10, 60⟩,
  ⟨197, 128, 8, 10, 40⟩,
  ⟨197, 129, 8, 10, 56⟩,
  ⟨197, 132, 8, 10, 58⟩,
  ⟨197, 133, 8, 10, 58⟩,
  ⟨197, 192, 8, 10, 54⟩,
  ⟨197, 196, 8, 10, 56⟩,
  ⟨198, 2, 10, 8, 40⟩,
  ⟨198, 4, 10, 10, 40⟩,
  ⟨198, 64, 10, 8, 38⟩,
  ⟨198, 66, 10, 10, 60⟩,
  ⟨198, 68, 10, 10, 60⟩,
  ⟨198, 128, 8, 10, 40⟩,
  ⟨198, 130, 8, 10, 56⟩,
  ⟨198, 132, 8, 10, 54⟩,
  ⟨198, 192, 8, 10, 58⟩,
  ⟨198, 194, 8, 10, 58⟩,
  ⟨198, 196, 8, 10, 56⟩,
  ⟨199, 1, 8, 8, 46⟩,
  ⟨199, 2, 8, 8, 46⟩,
  ⟨199, 4, 8, 8, 46⟩,
  ⟨199, 5, 8, 10, 72⟩,
  ⟨199, 64, 8, 8, 46⟩,
  ⟨199, 66, 8, 10, 72⟩,
  ⟨199, 68, 8, 8, 72⟩,
  ⟨199, 128, 8, 8, 46⟩,
  ⟨199, 129, 8, 10, 70⟩,
  ⟨199, 130, 8, 10, 70⟩,
  ⟨199, 132, 8, 10, 72⟩,
  ⟨199, 133, 8, 10, 80⟩,
  ⟨199, 192, 8, 10, 72⟩,
  ⟨199, 194, 8, 10, 80⟩,
  ⟨199, 196, 8, 10, 82⟩,
  ⟨200, 8, 10, 10, 30⟩,
  ⟨200, 64, 10, 10, 30⟩,
  ⟨200, 72, 10, 10, 40⟩,
  ⟨200, 128, 10, 10, 30⟩,
  ⟨200, 136, 8, 10, 40⟩,
  ⟨200, 192, 8, 10, 40⟩,
  ⟨200, 200, 0, 10, 30⟩,
  ⟨201, 1, 10, 10, 40⟩,
  ⟨201, 8, 10, 8, 40⟩,
  ⟨201, 9, 10, 10, 60⟩,
  ⟨201, 64, 10, 10, 40⟩,
  ⟨201, 72, 10, 10, 60⟩,
  ⟨201, 128, 10, 10, 40⟩,
  ⟨201, 129, 8, 10, 58⟩,
  ⟨201, 136, 8, 10, 60⟩,
  ⟨201, 137, 8, 10, 58⟩,
  ⟨201, 192, 8, 10, 58⟩,
  ⟨201, 200, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L7Range194Keys : erdos1011PriceS10A5L7Range194Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range194Domain 194 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range194Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range194Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range194 {R J : Nat}
    (hR : 194 ≤ R ∧ R < 202) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range194Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range194Keys erdos1011PriceS10A5L7Range194Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range194

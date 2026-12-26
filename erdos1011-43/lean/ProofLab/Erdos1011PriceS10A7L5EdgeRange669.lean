import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange669Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange669Table : List Erdos1011PriceWitness := [
  ⟨669, 1, 8, 6, 56⟩,
  ⟨669, 4, 8, 6, 56⟩,
  ⟨669, 5, 8, 8, 90⟩,
  ⟨669, 8, 8, 8, 56⟩,
  ⟨669, 9, 8, 8, 90⟩,
  ⟨669, 16, 8, 8, 56⟩,
  ⟨669, 20, 8, 8, 90⟩,
  ⟨669, 128, 8, 8, 56⟩,
  ⟨669, 129, 8, 8, 90⟩,
  ⟨669, 132, 8, 8, 90⟩,
  ⟨669, 133, 8, 10, 110⟩,
  ⟨669, 136, 8, 10, 90⟩,
  ⟨669, 137, 8, 10, 110⟩,
  ⟨669, 144, 8, 10, 90⟩,
  ⟨669, 148, 8, 10, 110⟩,
  ⟨669, 512, 8, 8, 56⟩,
  ⟨669, 513, 8, 8, 90⟩,
  ⟨669, 516, 8, 8, 90⟩,
  ⟨669, 517, 8, 10, 110⟩,
  ⟨669, 520, 8, 10, 90⟩,
  ⟨669, 521, 8, 10, 110⟩,
  ⟨669, 528, 8, 10, 90⟩,
  ⟨669, 532, 8, 10, 110⟩,
  ⟨669, 640, 8, 10, 90⟩,
  ⟨669, 641, 8, 10, 110⟩,
  ⟨669, 644, 8, 10, 110⟩,
  ⟨669, 645, 8, 12, 118⟩,
  ⟨669, 648, 6, 12, 108⟩,
  ⟨669, 649, 6, 12, 114⟩,
  ⟨669, 656, 6, 12, 108⟩,
  ⟨669, 660, 6, 12, 114⟩,
  ⟨670, 2, 8, 6, 56⟩,
  ⟨670, 4, 8, 8, 56⟩,
  ⟨670, 8, 8, 8, 56⟩,
  ⟨670, 10, 8, 8, 90⟩,
  ⟨670, 16, 8, 6, 56⟩,
  ⟨670, 18, 8, 8, 90⟩,
  ⟨670, 20, 8, 8, 90⟩,
  ⟨670, 128, 8, 8, 56⟩,
  ⟨670, 130, 8, 8, 90⟩,
  ⟨670, 132, 8, 10, 90⟩,
  ⟨670, 136, 8, 10, 90⟩,
  ⟨670, 138, 8, 10, 110⟩,
  ⟨670, 144, 8, 8, 90⟩,
  ⟨670, 146, 8, 10, 110⟩,
  ⟨670, 148, 8, 10, 110⟩,
  ⟨670, 512, 8, 8, 56⟩,
  ⟨670, 514, 8, 8, 90⟩,
  ⟨670, 516, 8, 10, 90⟩,
  ⟨670, 520, 8, 10, 90⟩,
  ⟨670, 522, 8, 10, 110⟩,
  ⟨670, 528, 8, 8, 90⟩,
  ⟨670, 530, 8, 10, 110⟩,
  ⟨670, 532, 8, 10, 110⟩,
  ⟨670, 640, 8, 10, 90⟩,
  ⟨670, 642, 8, 10, 110⟩,
  ⟨670, 644, 6, 12, 108⟩,
  ⟨670, 648, 6, 12, 108⟩,
  ⟨670, 650, 6, 12, 114⟩,
  ⟨670, 656, 8, 10, 110⟩,
  ⟨670, 658, 8, 12, 118⟩,
  ⟨670, 660, 6, 12, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange669Keys : erdos1011PriceS10A7L5EdgeRange669Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange669Domain 669 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange669Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange669Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange669 {R J : Nat}
    (hR : 669 ≤ R ∧ R < 671) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange669Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange669Keys erdos1011PriceS10A7L5EdgeRange669Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange669

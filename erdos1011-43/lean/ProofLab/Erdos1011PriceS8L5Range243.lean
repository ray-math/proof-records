import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range243Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range243Table : List Erdos1011PriceWitness := [
  ⟨243, 1, 4, 4, 24⟩,
  ⟨243, 2, 4, 2, 24⟩,
  ⟨243, 16, 4, 2, 24⟩,
  ⟨243, 18, 3, 4, 40⟩,
  ⟨243, 32, 4, 4, 24⟩,
  ⟨243, 33, 3, 5, 42⟩,
  ⟨243, 34, 3, 5, 42⟩,
  ⟨243, 48, 3, 5, 42⟩,
  ⟨243, 50, 3, 5, 51⟩,
  ⟨243, 64, 4, 4, 24⟩,
  ⟨243, 65, 3, 5, 42⟩,
  ⟨243, 66, 3, 5, 42⟩,
  ⟨243, 80, 3, 5, 42⟩,
  ⟨243, 82, 3, 5, 51⟩,
  ⟨243, 96, 3, 5, 42⟩,
  ⟨243, 97, 2, 8, 54⟩,
  ⟨243, 98, 3, 6, 53⟩,
  ⟨243, 112, 3, 6, 53⟩,
  ⟨243, 114, 3, 7, 59⟩,
  ⟨243, 128, 4, 4, 24⟩,
  ⟨243, 129, 3, 5, 42⟩,
  ⟨243, 130, 3, 5, 42⟩,
  ⟨243, 144, 3, 5, 42⟩,
  ⟨243, 146, 3, 5, 51⟩,
  ⟨243, 160, 3, 5, 42⟩,
  ⟨243, 161, 2, 8, 54⟩,
  ⟨243, 162, 3, 6, 53⟩,
  ⟨243, 176, 3, 6, 53⟩,
  ⟨243, 178, 3, 7, 59⟩,
  ⟨243, 192, 3, 5, 42⟩,
  ⟨243, 193, 2, 8, 54⟩,
  ⟨243, 194, 3, 6, 53⟩,
  ⟨243, 208, 3, 6, 53⟩,
  ⟨243, 210, 3, 7, 59⟩,
  ⟨243, 224, 2, 8, 50⟩,
  ⟨243, 225, 0, 10, 56⟩,
  ⟨243, 226, 0, 10, 56⟩,
  ⟨243, 240, 0, 10, 56⟩,
  ⟨243, 242, 0, 8, 60⟩,
  ⟨244, 4, 6, 2, 28⟩,
  ⟨244, 16, 6, 2, 28⟩,
  ⟨244, 20, 4, 4, 44⟩,
  ⟨244, 32, 4, 6, 30⟩,
  ⟨244, 36, 4, 6, 44⟩,
  ⟨244, 48, 4, 6, 44⟩,
  ⟨244, 52, 4, 6, 50⟩,
  ⟨244, 64, 4, 6, 30⟩,
  ⟨244, 68, 4, 6, 44⟩,
  ⟨244, 80, 4, 6, 44⟩,
  ⟨244, 84, 4, 6, 50⟩,
  ⟨244, 96, 4, 6, 44⟩,
  ⟨244, 100, 3, 7, 52⟩,
  ⟨244, 112, 3, 7, 52⟩,
  ⟨244, 116, 4, 8, 52⟩,
  ⟨244, 128, 4, 6, 30⟩,
  ⟨244, 132, 4, 6, 44⟩,
  ⟨244, 144, 4, 6, 44⟩,
  ⟨244, 148, 4, 6, 50⟩,
  ⟨244, 160, 4, 6, 44⟩,
  ⟨244, 164, 3, 7, 52⟩,
  ⟨244, 176, 3, 7, 52⟩,
  ⟨244, 180, 4, 8, 52⟩,
  ⟨244, 192, 4, 6, 44⟩,
  ⟨244, 196, 3, 7, 52⟩,
  ⟨244, 208, 3, 7, 52⟩,
  ⟨244, 212, 4, 8, 52⟩,
  ⟨244, 224, 2, 8, 44⟩,
  ⟨244, 228, 0, 10, 46⟩,
  ⟨244, 240, 0, 10, 46⟩,
  ⟨244, 244, 0, 8, 50⟩]

theorem erdos1011PriceS8L5Range243Keys : erdos1011PriceS8L5Range243Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range243Domain 243 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range243Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range243Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range243 {R J : Nat}
    (hR : 243 ≤ R ∧ R < 245) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range243Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range243Keys erdos1011PriceS8L5Range243Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range243

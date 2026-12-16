import type {
  ActionDefinition,
  ActionMetadata,
  ActionParam,
  ActionReturnTypeForOptions,
  ApplyActionOptions,
  ApplyBatchActionOptions,
} from '@osdk/client';
import { $osdkMetadata } from '../../OntologyMetadata.js';

export namespace verifyResonanceSymmetry {
  // Represents the definition of the parameters for the action
  export type ParamsDefinition = {
    canonicalTargetId: {
      displayName: 'CanonicalTargetId';
      multiplicity: false;
      nullable: true;
      type: 'string';
    };
    createdAt: {
      displayName: 'CreatedAt';
      multiplicity: false;
      nullable: false;
      type: 'timestamp';
    };
    egressPermitted: {
      displayName: 'EgressPermitted';
      multiplicity: false;
      nullable: false;
      type: 'boolean';
    };
    emergentMode: {
      displayName: 'EmergentMode';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    executionMode: {
      displayName: 'ExecutionMode';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    governanceStatus: {
      displayName: 'GovernanceStatus';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    incidenceLeft: {
      displayName: 'IncidenceLeft';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    incidenceRight: {
      displayName: 'IncidenceRight';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    isMultiValued: {
      displayName: 'IsMultiValued';
      multiplicity: false;
      nullable: true;
      type: 'boolean';
    };
    isSymmetric: {
      displayName: 'IsSymmetric';
      multiplicity: false;
      nullable: true;
      type: 'boolean';
    };
    lastVerified: {
      displayName: 'LastVerified';
      multiplicity: false;
      nullable: true;
      type: 'timestamp';
    };
    ontologyVerificationState: {
      displayName: 'OntologyVerificationState';
      multiplicity: false;
      nullable: true;
      type: 'string';
    };
    repositoryAnchorId: {
      displayName: 'RepositoryAnchorId';
      multiplicity: false;
      nullable: true;
      type: 'string';
    };
    resonanceId: {
      displayName: 'ResonanceId';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    updatedAt: {
      displayName: 'UpdatedAt';
      multiplicity: false;
      nullable: true;
      type: 'timestamp';
    };
    validationDigest: {
      displayName: 'ValidationDigest';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
  };

  /**
   * Runs the ResonanceSpec check to confirm that a resonance relation satisfies the symmetric physical law.
   */
  export interface Params {
    readonly canonicalTargetId?: ActionParam.PrimitiveType<'string'> | null;

    readonly createdAt: ActionParam.PrimitiveType<'timestamp'>;

    readonly egressPermitted: ActionParam.PrimitiveType<'boolean'>;

    readonly emergentMode: ActionParam.PrimitiveType<'string'>;

    readonly executionMode: ActionParam.PrimitiveType<'string'>;

    readonly governanceStatus: ActionParam.PrimitiveType<'string'>;

    readonly incidenceLeft: ActionParam.PrimitiveType<'string'>;

    readonly incidenceRight: ActionParam.PrimitiveType<'string'>;

    readonly isMultiValued?: ActionParam.PrimitiveType<'boolean'> | null;

    readonly isSymmetric?: ActionParam.PrimitiveType<'boolean'> | null;

    readonly lastVerified?: ActionParam.PrimitiveType<'timestamp'> | null;

    readonly ontologyVerificationState?: ActionParam.PrimitiveType<'string'> | null;

    readonly repositoryAnchorId?: ActionParam.PrimitiveType<'string'> | null;

    readonly resonanceId: ActionParam.PrimitiveType<'string'>;

    readonly updatedAt?: ActionParam.PrimitiveType<'timestamp'> | null;

    readonly validationDigest: ActionParam.PrimitiveType<'string'>;
  }

  // Represents a fqn of the action
  export interface Signatures {
    /**
     * Runs the ResonanceSpec check to confirm that a resonance relation satisfies the symmetric physical law.
     */
    applyAction<OP extends ApplyActionOptions>(
      args: verifyResonanceSymmetry.Params,
      options?: OP,
    ): Promise<ActionReturnTypeForOptions<OP>>;

    batchApplyAction<OP extends ApplyBatchActionOptions>(
      args: ReadonlyArray<verifyResonanceSymmetry.Params>,
      options?: OP,
    ): Promise<ActionReturnTypeForOptions<OP>>;
  }
}

/**
 * Runs the ResonanceSpec check to confirm that a resonance relation satisfies the symmetric physical law.
 *
 * **Note on null values:** _For optional parameters, explicitly providing a null value instead of undefined
 * can change the behavior of the applied action. If prefills are configured, null prevents them
 * from being applied. If a parameter modifies an object's property, null will clear the data from
 * the object, whereas undefined would not modify that property._
 * @param {ActionParam.PrimitiveType<"string">} [canonicalTargetId]
 * @param {ActionParam.PrimitiveType<"timestamp">} createdAt
 * @param {ActionParam.PrimitiveType<"boolean">} egressPermitted
 * @param {ActionParam.PrimitiveType<"string">} emergentMode
 * @param {ActionParam.PrimitiveType<"string">} executionMode
 * @param {ActionParam.PrimitiveType<"string">} governanceStatus
 * @param {ActionParam.PrimitiveType<"string">} incidenceLeft
 * @param {ActionParam.PrimitiveType<"string">} incidenceRight
 * @param {ActionParam.PrimitiveType<"boolean">} [isMultiValued]
 * @param {ActionParam.PrimitiveType<"boolean">} [isSymmetric]
 * @param {ActionParam.PrimitiveType<"timestamp">} [lastVerified]
 * @param {ActionParam.PrimitiveType<"string">} [ontologyVerificationState]
 * @param {ActionParam.PrimitiveType<"string">} [repositoryAnchorId]
 * @param {ActionParam.PrimitiveType<"string">} resonanceId
 * @param {ActionParam.PrimitiveType<"timestamp">} [updatedAt]
 * @param {ActionParam.PrimitiveType<"string">} validationDigest
 */
export interface verifyResonanceSymmetry extends ActionDefinition<verifyResonanceSymmetry.Signatures> {
  __DefinitionMetadata?: {
    apiName: 'verifyResonanceSymmetry';
    description: 'Runs the ResonanceSpec check to confirm that a resonance relation satisfies the symmetric physical law.';
    displayName: 'Verify Resonance Symmetry';
    modifiedEntities: {
      ResonanceRelation: {
        created: true;
        modified: false;
      };
    };
    parameters: verifyResonanceSymmetry.ParamsDefinition;
    rid: 'ri.action.verify-resonance-symmetry';
    status: 'ACTIVE';
    type: 'action';
    unsanitizedApiName: 'verify-resonance-symmetry';

    signatures: verifyResonanceSymmetry.Signatures;
  };
  apiName: 'verifyResonanceSymmetry';
  type: 'action';
  unsanitizedApiName: 'verify-resonance-symmetry';
  osdkMetadata: typeof $osdkMetadata;
}

export const verifyResonanceSymmetry: verifyResonanceSymmetry = {
  apiName: 'verifyResonanceSymmetry',
  type: 'action',
  unsanitizedApiName: 'verify-resonance-symmetry',
  osdkMetadata: $osdkMetadata,
};
